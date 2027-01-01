#!/usr/bin/env python3
"""The rules of the decisions record and the revisions record (standard library only).

Shared by build_status.py, gate_validate.py, decide.py and new_revision.py, so that a line one tool accepts
is a line every tool accepts.

records/decisions.jsonl   one decision per line: a status assigned or lifted (append-only)
records/revisions.json    the wording of each result card and admitted contribution, revision by revision; revision 1
                          of a contribution also names the replay record it was admitted on ("admitted_on"), and
                          every later revision of it the replay record of its folder at that time ("replayed_on")
records/status.json       derived from results.json, disclosures.json and the two files above; never edited

A revision is pinned by the sha256 of the canonical JSON of what is claimed: for a result card
"statement_tex" and "macros", the latter being an object name -> {args, body} with the bodies, from
records/macros.json and for the card's paper, of exactly the macros named in the card's "macros_used"; for a
contribution "kind", "title", "statement", "hypotheses", "held_fixed", "targets", "sources", "limits",
"falsifier", "ai_use" and "contributor" (CONTRIBUTION_FIELDS below).
"""
import datetime
import hashlib
import json
import pathlib
import re

import build_checks_index
import gate_validate

DECISIONS = "records/decisions.jsonl"
REVISIONS = "records/revisions.json"
STATUS = "records/status.json"
CHECK_RUNS = "records/check-runs"
PAPERS = ("uts", "letter")
DISCLOSED = "checked-as-disclosed"
RESULT_FIELDS = ("statement_tex",)
CONTRIBUTION_FIELDS = ("kind", "title", "statement", "hypotheses", "held_fixed", "targets", "sources", "limits",
                       "falsifier", "ai_use", "contributor")
PATH_KEYS = ("file", "script", "record_path")
LOCAL_PATH = re.compile(r"/(Users|home|private)/\w")
CHANGED = "statement changed without a new revision; run tools/new_revision.py"
FROZEN = "the folder of an admitted contribution is frozen at its latest recorded replay"
SHA256 = re.compile(r"[0-9a-f]{64}")


# ---- wording -----------------------------------------------------------------
def macro_table(root):
    """paper -> name -> {args, body} from records/macros.json; a row that names no paper serves every paper."""
    data = gate_validate.load_json(pathlib.Path(root) / "records" / "macros.json")
    table = {p: {} for p in PAPERS}
    for row in gate_validate.cards_in(data, "macros") or []:
        for paper in ([row["paper"]] if row.get("paper") in PAPERS else PAPERS):
            table[paper][row["name"]] = {"args": row.get("args", 0), "body": row["body"]}
    return table


def content_of(card, is_result, macros=None):
    """What a revision pins. A result card needs `macros`, the table of macro_table()."""
    fields = RESULT_FIELDS if is_result else CONTRIBUTION_FIELDS
    content = {f: card[f] for f in fields if f in card}
    if is_result:
        known = macros.get(card.get("paper"), {})
        content["macros"] = {n: known[n] for n in card.get("macros_used") or [] if n in known}
    return content


def content_hash(content):
    return hashlib.sha256(json.dumps(content, sort_keys=True, ensure_ascii=False).encode("utf-8")).hexdigest()


def valid_date(text):
    if not isinstance(text, str) or not re.fullmatch(r"\d{4}-\d{2}-\d{2}", text):
        return False
    try:
        datetime.datetime.strptime(text, "%Y-%m-%d")
    except ValueError:
        return False
    return True


# ---- reading -----------------------------------------------------------------
def result_cards(root):
    data = gate_validate.load_json(pathlib.Path(root) / "records" / "results.json")
    return [c for c in gate_validate.cards_in(data, "results") or []
            if isinstance(c, dict) and isinstance(c.get("id"), str)]


def contribution_folders(root):
    """card id -> folder, for every contribution folder with a readable card."""
    out = {}
    base = pathlib.Path(root) / "contributions"
    for folder in sorted(p for p in base.iterdir() if p.is_dir()) if base.is_dir() else []:
        try:
            card = gate_validate.load_json(folder / "card.json")
        except gate_validate.UNREADABLE:
            continue
        if isinstance(card, dict) and isinstance(card.get("id"), str):
            out.setdefault(card["id"], folder)
    return out


def read_revisions(root):
    """(id -> list of entries, errors)."""
    path = pathlib.Path(root) / REVISIONS
    if not path.is_file():
        return {}, ["%s: not present" % REVISIONS]
    try:
        data = gate_validate.load_json(path)
    except ValueError as exc:
        return {}, ["%s: %s" % (REVISIONS, exc)]
    cards = data.get("cards") if isinstance(data, dict) else None
    if not isinstance(cards, dict):
        return {}, ["%s: no object \"cards\"" % REVISIONS]
    errors, good = [], {}
    for cid, entries in sorted(cards.items()):
        where = "%s: %s" % (REVISIONS, cid)
        if not isinstance(entries, list) or not entries or not all(isinstance(e, dict) for e in entries):
            errors.append("%s: needs a list of revisions" % where)
            continue
        good[cid] = entries
        for n, entry in enumerate(entries, 1):
            if entry.get("revision") != n:
                errors.append("%s: revisions must be numbered 1, 2, 3 in order" % where)
            if not valid_date(entry.get("date")) or not str(entry.get("reason") or "").strip():
                errors.append("%s: revision %d needs a date (YYYY-MM-DD) and a reason" % (where, n))
            content = entry.get("content")
            if not isinstance(content, dict) or content_hash(content) != entry.get("sha256"):
                errors.append("%s: stored wording of revision %d does not match its sha256" % (where, n))
    return good, errors


def revision_errors(root, only=None):
    """Every result card has an entry and its present wording is the last revision; the same for admitted
    contributions. `only` limits the check to these contribution folders."""
    revisions, errors = read_revisions(root)
    if errors and not revisions:
        return errors
    results = {c["id"]: c for c in result_cards(root)}
    folders = contribution_folders(root)
    if only is not None:
        results, errors = {}, []
        folders = {}
        for folder in map(pathlib.Path, only):
            try:
                folders[gate_validate.load_json(folder / "card.json")["id"]] = folder.resolve()
            except (OSError, RecursionError, ValueError, KeyError, TypeError):
                continue  # reported by the validator itself

    try:
        macros = macro_table(root)
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
        return errors + ["records/macros.json: cannot be read (%s)" % type(exc).__name__]

    def compare(cid, card, is_result):
        last = revisions[cid][-1]
        try:
            content = content_of(card, is_result, macros)
            digest = content_hash(content)
        except (RecursionError, UnicodeError, TypeError) as exc:
            errors.append("%s: %s: the card is unreadable (%s)" % (REVISIONS, cid, type(exc).__name__))
            return
        if digest == last.get("sha256"):
            return
        note = ""
        if is_result:
            old = (last.get("content") or {}).get("macros") or {}
            changed = sorted(n for n in set(old) | set(content["macros"]) if old.get(n) != content["macros"].get(n))
            if changed:
                note = " (the result page depends on changed macro %s)" % ", ".join(changed)
        errors.append("%s: %s: %s %s --reason \"...\"%s%s"
                      % (REVISIONS, cid, CHANGED, cid, "" if is_result else " --replay RECORD", note))

    for cid, card in results.items():
        if cid not in revisions:
            errors.append("%s: %s: result card has no entry; run tools/new_revision.py %s --reason \"...\""
                          % (REVISIONS, cid, cid))
        else:
            compare(cid, card, True)
    for cid, folder in folders.items():
        if cid in results or cid not in revisions:
            continue  # not admitted: a proposal
        if folder.name.startswith("EXAMPLE-"):
            errors.append("%s: %s: an example folder can never be admitted" % (REVISIONS, cid))
        errors.extend(admitted_errors(root, cid, revisions[cid]))
        compare(cid, gate_validate.load_json(folder / "card.json"), False)
    if only is None:
        for cid in sorted(set(revisions) - set(results) - set(folders)):
            errors.append("%s: %s: has an entry but there is no card with this id" % (REVISIONS, cid))
    return errors


# ---- evidence ----------------------------------------------------------------
def missing_evidence(root, status, evidence):
    """The keys that schema/status.json requires for this status and that are absent or empty."""
    vocabulary = gate_validate.load_json(pathlib.Path(root) / "schema" / "status.json")["statuses"]
    required = next((s["evidence_required"] for s in vocabulary if s["id"] == status), [])
    def empty(value):
        # evidence is text; a list, an object, a number or a truth value typed by hand is not evidence
        return not isinstance(value, str) or gate_validate.is_placeholder(value)
    return [k for k in required if empty(evidence.get(k, "")) and not (k == "successor_id" and evidence.get(k) == "none")]


def repo_file(root, name):
    """The regular file named by a relative path, if it really lies inside the repository."""
    if not isinstance(name, str) or not name:
        return None
    root = pathlib.Path(root).resolve()
    try:
        target = gate_validate.inside(root, name)
    except (OSError, ValueError):
        return None
    if target is None or root not in target.resolve().parents:
        return None
    return target


def file_sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def folder_sha256(folder):
    """sha256 over the sorted list of (relative path, sha256 of the file) of every file, __pycache__ excepted."""
    folder = pathlib.Path(folder)
    pairs = sorted((p.relative_to(folder).as_posix(), file_sha256(p)) for p in folder.rglob("*")
                   if p.is_file() and "__pycache__" not in p.relative_to(folder).parts)
    return hashlib.sha256(json.dumps(pairs).encode("utf-8")).hexdigest()


def replay_evidence(run):
    """The evidence for "replayed", or None if the run does not meet the definition in schema/status.json."""
    controls = run.get("controls") or []
    if run.get("exit") != 0 or not str(run.get("output_equal")).startswith("yes"):
        return None
    if not controls or any(c.get("record_status") != "FAIL" for c in controls):
        return None
    if not re.fullmatch(r"[0-9a-f]{40}", str(run.get("commit"))) or not run.get("record_path"):
        return None
    return {"record_path": run["record_path"], "commit": run["commit"]}


def compared_fields(check):
    """The fields a replay compares with the expected record: STATUS and values always, whatever compare_fields
    says."""
    always = ["STATUS", "values"]
    return always + [f for f in check.get("compare_fields", []) if f not in always]


def main_run_errors(record):
    """The main run of a replay record, and the three checksums a record carries."""
    errors = []
    run = record.get("check")
    if not isinstance(run, dict):
        errors.append("replay record: it has no object 'check' for the main run")
        run = {}
    elif type(run.get("exit")) is not int or run["exit"] != 0:
        errors.append("replay record: check.exit is not 0, so the main run did not pass")
    for name, value in (("check.record_sha256", run.get("record_sha256")),
                        ("script_sha256", record.get("script_sha256")),
                        ("folder_sha256", record.get("folder_sha256"))):
        if not isinstance(value, str) or not SHA256.fullmatch(value):
            errors.append("replay record: %s is not 64 lower-case hexadecimal digits" % name)
    return errors


def gate_record_errors(root, card_id, evidence, record, pinned=None, pinned_name="admitted_on"):
    """A record written by tools/gate_replay.py. Its script and folder checksums are compared with the tree or,
    if `pinned` is given (the "admitted_on" or "replayed_on" block of an admitted contribution), with the ones
    stored there."""
    errors = []
    if record.get("STATUS") != "PASS":
        errors.append("replay record: STATUS is not PASS")
    if record.get("card_id") != card_id:
        errors.append("replay record: card_id is not %s" % card_id)
    if record.get("commit") != evidence.get("commit"):
        errors.append("replay record: commit differs from the commit in the evidence")
    if not isinstance(record.get("commit"), str) or not re.fullmatch(r"[0-9a-f]{40}", record["commit"]):
        errors.append("replay record: commit is not 40 hexadecimal digits")
    controls = record.get("controls")
    if not isinstance(controls, list) or not controls or any(
            not isinstance(c, dict) or c.get("record_status") != "FAIL" for c in controls):
        errors.append("replay record: needs at least one control, and every record_status must be FAIL")
    errors += main_run_errors(record)
    folder = contribution_folders(root).get(card_id)
    if folder is None:
        return errors + ["replay record: no contribution folder holds the script of %s" % card_id]
    try:
        card = gate_validate.load_json(folder / "card.json")
        digest = folder_sha256(folder)
    except gate_validate.UNREADABLE as exc:
        return errors + ["replay record: the contribution folder is unreadable (%s)" % type(exc).__name__]
    check = card.get("check")
    name = check.get("script") if isinstance(check, dict) else None
    listed = check.get("compare_fields", []) if isinstance(check, dict) else None
    run = record.get("check")
    if not isinstance(listed, list):
        errors.append("replay record: the card has no check block that says which fields are compared")
    elif isinstance(run, dict) and run.get("compared_fields") != compared_fields(check):
        errors.append("replay record: check.compared_fields are not exactly the fields the card requires (%s)"
                      % json.dumps(compared_fields(check)))
    script = repo_file(root, (folder.relative_to(root) / name).as_posix()) if isinstance(name, str) else None
    if record.get("script") != name or script is None:
        errors.append("replay record: script is not the check script of the card")
    elif pinned is None and record.get("script_sha256") != file_sha256(script):
        errors.append("replay record: script_sha256 differs from the script in the tree")
    if record.get("problems") != []:
        errors.append("replay record: its list of problems is missing or not empty")
    errors += control_errors(card.get("controls"), controls)
    if pinned is None:
        if record.get("folder_sha256") != digest:
            errors.append("replay record: folder_sha256 differs: the folder changed since the replay; lift the status "
                          "or record a new replay")
    else:
        for key in ("script_sha256", "folder_sha256"):
            if not isinstance(pinned.get(key), str) or record.get(key) != pinned[key]:
                errors.append("replay record: %s differs from the one stored in %s" % (key, pinned_name))
    return errors


# ---- admission ---------------------------------------------------------------
def admission_errors(root, card_id, record_path, pinned=None, pinned_name="admitted_on"):
    """Why the file at record_path (relative to the repository) is not a passing replay record of the check of
    this contribution. Without `pinned`: the act of recording a revision, judged against the tree. With it: the
    later proof of that act, whose commit and checksums are the stored ones."""
    root = pathlib.Path(root).resolve()
    target = repo_file(root, record_path)
    if target is None:
        return ["replay record: not a file inside the repository"]
    try:
        record = gate_validate.load_json(target)
    except gate_validate.UNREADABLE:
        return ["replay record: does not parse as JSON"]
    if not isinstance(record, dict):
        return ["replay record: is not a JSON object"]
    evidence = record if pinned is None else pinned
    return gate_record_errors(root, card_id, {"commit": evidence.get("commit")}, record, pinned, pinned_name)


def folder_changes(root, cid, block):
    """The names of the checksums of `block` that the contribution folder no longer has."""
    root = pathlib.Path(root).resolve()
    folder = contribution_folders(root)[cid]
    now = {}
    try:
        now["folder_sha256"] = folder_sha256(folder)
        name = gate_validate.load_json(folder / "card.json")["check"]["script"]
        now["script_sha256"] = file_sha256(folder / name)
    except gate_validate.UNREADABLE + (KeyError, TypeError):
        pass  # what cannot be computed counts as changed
    return [k for k in ("folder_sha256", "script_sha256") if k not in now or now[k] != block.get(k)]


def admitted_errors(root, cid, entries):
    """The latest revision of an admitted contribution must name a replay record that still passes, and the
    folder must be the one that was replayed."""
    where = "%s: %s" % (REVISIONS, cid)
    number = len(entries)
    key = "admitted_on" if number == 1 else "replayed_on"
    repair = ("record a new revision with a fresh passing replay: tools/gate_replay.py --out RECORD, then "
              "tools/new_revision.py %s --reason \"...\" --replay RECORD" % cid)
    block = entries[-1].get(key)
    if not isinstance(block, dict) or not isinstance(block.get("record_path"), str):
        return ["%s: revision %d has no %s that names a replay record; %s" % (where, number, key, repair)]
    errors = ["%s: %s record %s: %s" % (where, key, block["record_path"], e)
              for e in admission_errors(root, cid, block["record_path"], block, key)]
    changed = folder_changes(root, cid, block)
    if changed:
        errors.append("%s: %s (revision %d), and it has changed since (%s); %s"
                      % (where, FROZEN, number, ", ".join(changed), repair))
    return errors


def control_errors(wanted, got):
    """Each control of the card must appear in the record as having failed in the way the card says."""
    wanted = wanted if isinstance(wanted, list) else []
    got = got if isinstance(got, list) else []
    if len(wanted) != len(got):
        return ["replay record: it has %d control(s), the card has %d" % (len(got), len(wanted))]
    errors = []
    for i, (ctl, run) in enumerate(zip(wanted, got)):
        ctl = ctl if isinstance(ctl, dict) else {}
        run = run if isinstance(run, dict) else {}
        if type(run.get("exit")) is not int or run["exit"] != ctl.get("exit"):
            errors.append("replay record: control %d did not end with the exit code of the card" % i)
        observed = run.get("differs_in_observed")
        named = ctl.get("differs_in")
        if not isinstance(observed, list) or not isinstance(named, list) or any(f not in observed for f in named):
            errors.append("replay record: control %d did not change every field named in differs_in" % i)
    return errors


def run_entries(root, path):
    """The runs listed in a file under records/check-runs/, each with the commit its file names."""
    target = repo_file(root, path)
    folder = pathlib.Path(root).resolve() / CHECK_RUNS
    if target is None or folder not in target.resolve().parents:
        return None
    try:
        data = gate_validate.load_json(target)
    except ValueError:
        return None
    runs = data.get("runs") if isinstance(data, dict) else data
    if not isinstance(runs, list):
        return None
    commit = data.get("commit") if isinstance(data, dict) else None
    return [dict(r, commit=r.get("commit", commit)) for r in runs if isinstance(r, dict)]


def deposited_run_errors(root, evidence):
    """A run of a deposited script, read from the run files under records/check-runs/."""
    root = pathlib.Path(root).resolve()
    index = gate_validate.load_json(root / "records" / "checks.json")["scripts"]
    script = next((s for s in index if s["id"] == evidence.get("script")), None)
    if script is None:
        return ["replay evidence: script must be the id of a script in records/checks.json"]
    key = "/".join(script["path"].split("/")[-2:])
    runs = [r for r in run_entries(root, evidence["record_path"]) or [] if r.get("script") == key]
    if len(runs) != 1:
        return ["replay evidence: record_path does not list exactly one run of %s" % key]
    run = runs[0]
    controls, commits = run.get("controls") or [], [run.get("commit")]
    if evidence.get("controls_path"):
        controls = [r for r in run_entries(root, evidence["controls_path"]) or [] if r.get("script") == key]
        commits += [c.get("commit") for c in controls]
    errors = []
    if any(c != evidence.get("commit") for c in commits):
        errors.append("replay evidence: the run files do not name the commit in the evidence")
    failed = [{"record_status": "FAIL"} if isinstance(c, dict) and (
        c.get("record_status") == "FAIL"
        or (c.get("failed_as_meant") is True and c.get("exit") not in (0, None))) else {} for c in controls]
    equal = build_checks_index.replay_of(run)["output_equal"]
    if replay_evidence({"exit": run.get("exit"), "output_equal": equal, "controls": failed,
                        "commit": run.get("commit"), "record_path": evidence["record_path"]}) is None:
        errors.append("replay evidence: the run files do not show exit 0, the expected output, a commit and "
                      "at least one control with every control reporting FAIL")
    pinned = run.get("script_sha256")
    meta = root / CHECK_RUNS / "scripts-meta.json"
    if pinned is None and meta.is_file():
        pinned = {r["script"]: r.get("sha256") for r in gate_validate.load_json(meta)["scripts"]}.get(key)
    target = repo_file(root, script["path"])
    if target is None or pinned != file_sha256(target):
        errors.append("replay evidence: the script in the tree is not the script that was run (sha256)")
    return errors


def replayed_errors(root, card_id, evidence):
    errors = []
    path = evidence.get("record_path")
    target = repo_file(root, path)
    if target is None:
        return errors + ["replay evidence: record_path is not a file inside the repository"]
    try:
        record = gate_validate.load_json(target)
    except gate_validate.UNREADABLE:
        return errors + ["replay evidence: record_path does not parse as JSON"]
    if isinstance(record, dict) and "card_id" in record:
        return errors + gate_record_errors(pathlib.Path(root).resolve(), card_id, evidence, record)
    if run_entries(root, path) is not None:
        return errors + deposited_run_errors(root, evidence)
    return errors + ["replay evidence: record_path does not show a run"]


def evidence_errors(root, card_id, status, evidence, in_force=True):
    """THE evidence rules. The files are read only for a status in force: a lifted line, or a line about an
    earlier revision, stays in the record even when the script it speaks of has changed since."""
    errors = ["'%s' needs evidence field '%s'" % (status, k) for k in missing_evidence(root, status, evidence)]
    if errors:
        return errors
    # the form of the evidence is tested on every line, the files only for a status in force
    if status == "disputed" and not re.fullmatch(r"https://[^\s\"'<>]+", str(evidence["issue_id"])):
        errors.append("'disputed' needs issue_id to be an https:// address")
    if status == "replayed" and not re.fullmatch(r"[0-9a-f]{40}", str(evidence["commit"])):
        errors.append("replay evidence: commit must be 40 hexadecimal digits")
    if not in_force or status == "disputed":
        return errors
    if status == "replayed":
        errors += replayed_errors(root, card_id, evidence)
    else:
        for key in PATH_KEYS:
            value = evidence.get(key)
            if value is not None and not str(value).startswith("https://") and repo_file(root, value) is None:
                errors.append("evidence '%s' names no file in the repository" % key)
    return errors


# ---- decisions ---------------------------------------------------------------
def in_force_at(line, current):
    """Whether an assignment that was not lifted holds at revision `current`. A dispute stays in force when the
    wording changes: only a lift with a reason ends it. Every other status holds for its own revision."""
    return line["revision"] == current or (line["status"] == "disputed" and line["revision"] < current)


def read_decisions(root):
    """([(line number, object)], errors)."""
    path = pathlib.Path(root) / DECISIONS
    if not path.is_file():
        return [], ["%s: not present" % DECISIONS]
    text = path.read_text(encoding="utf-8")
    lines = text.split("\n")
    if lines[-1] == "":
        lines.pop()

    def no_duplicates(pairs):
        if len(pairs) != len({k for k, _ in pairs}):
            raise ValueError("duplicate key in JSON object")
        return dict(pairs)

    out, errors = [], []
    for n, line in enumerate(lines, 1):
        try:
            out.append((n, json.loads(line, object_pairs_hook=no_duplicates)))
        except ValueError as exc:
            errors.append("%s line %d: not one JSON object (%s)" % (DECISIONS, n, exc))
    return out, errors


def check_decisions(root, lines, revisions):
    """(errors as [(line number, message)], the assignments in file order). An assignment is a dict with the
    assigning line under "line" and, if lifted, the lifting line under "lift"."""
    schema = gate_validate.load_json(pathlib.Path(root) / "schema" / "decision.schema.json")
    known = {c["id"] for c in result_cards(root)}
    known |= set(contribution_folders(root)) & set(revisions)
    errors, assigned = [], []
    for n, line in lines:
        found = gate_validate.check_schema(line, schema)
        if not found:
            if not valid_date(line["date"]):
                found.append("date: not a date in the form YYYY-MM-DD")
            if not line["by"].strip():
                found.append("by: is empty")
            if LOCAL_PATH.search(json.dumps(line)):
                found.append("a local path does not belong in the record")
            if line["card"] not in known:
                found.append("card '%s' does not exist (a result card or an admitted contribution)" % line["card"])
            elif not 1 <= line["revision"] <= len(revisions.get(line["card"], [])):
                found.append("revision %d of '%s' does not exist" % (line["revision"], line["card"]))
            if (line["action"] == "lift" or line["status"] == "withdrawn") and not str(line.get("reason") or "").strip():
                found.append("a non-empty reason is required to lift a status and for 'withdrawn'")
        if found:
            errors += [(n, e) for e in found]
            continue
        if line["action"] == "assign":
            # two identical standing lines could never be told apart by a lift
            same = [a for a in assigned if a["lift"] is None and a["line"]["evidence"] == line["evidence"]
                    and all(a["line"][k] == line[k] for k in ("card", "revision", "status"))]
            if same:
                errors.append((n, "assign: '%s' with the same evidence already stands on line %d"
                               % (line["status"], same[0]["number"])))
                continue
            assigned.append({"number": n, "line": line, "lift": None})
            continue
        match = [a for a in assigned if a["lift"] is None
                 and all(a["line"][k] == line[k] for k in ("card", "revision", "status"))
                 and all(a["line"]["evidence"].get(k) == v for k, v in line["evidence"].items())]
        if len(match) == 1:
            match[0]["lift"] = line
        elif match:
            standing = "; ".join("line %d (%s)" % (a["number"], ", ".join(
                "%s=%s" % kv for kv in sorted(a["line"]["evidence"].items()))) for a in match)
            errors.append((n, "lift: %d assignments of '%s' to '%s' revision %d are standing; give evidence that "
                           "only one of them has. Standing: %s"
                           % (len(match), line["status"], line["card"], line["revision"], standing)))
        else:
            errors.append((n, "lift: no earlier assignment of '%s' to '%s' revision %d that is not already lifted"
                           % (line["status"], line["card"], line["revision"])))
    for a in assigned:
        line = a["line"]
        live = a["lift"] is None and in_force_at(line, len(revisions[line["card"]]))
        errors += [(a["number"], e) for e in evidence_errors(root, line["card"], line["status"],
                                                             line["evidence"], live)]
    return sorted(errors, key=lambda e: e[0]), assigned


def line_errors(errors):
    return ["%s line %d: %s" % (DECISIONS, n, e) for n, e in errors]


# ---- derivation --------------------------------------------------------------
def card_statuses(cards, disclosures, revisions, assigned, contributions=()):
    out = {}
    ids = [(c["id"], c.get("paper")) for c in cards] + [(cid, None) for cid in contributions]
    for cid, paper in ids:
        current = len(revisions[cid])
        entries = [{"status": "stated", "evidence": {}}]
        if paper in PAPERS:
            found = disclosures[paper]  # a missing paper is an error, not a silent gap
            evidence = {k: found[k] for k in ("paper", "section", "pdf_page", "quote")}
            if evidence["paper"] != paper or not evidence["quote"] or not evidence["pdf_page"] >= 1:
                raise ValueError("disclosures.json: bad entry for " + paper)
            entries.append({"status": DISCLOSED, "evidence": evidence})
        history = []
        for a in assigned:
            line, lift = a["line"], a["lift"]
            if line["card"] != cid:
                continue
            entry = {"status": line["status"], "evidence": line["evidence"], "date": line["date"]}
            if lift is None and in_force_at(line, current):
                entry.update({"by": line["by"], "reason": line.get("reason", "")})
                if line["revision"] != current:
                    entry["raised_on_revision"] = line["revision"]
                entries.append(entry)
                continue
            entry["revision"] = line["revision"]
            if lift is None:
                entry.update({"state": "earlier-revision", "reason": line.get("reason", "")})
            else:
                entry.update({"state": "lifted", "assigned": line["date"], "date": lift["date"],
                              "reason": lift["reason"]})
            history.append(entry)
        out[cid] = {"revision": current, "status": entries, "history": history}
    return out


def derive(root):
    """(the text of records/status.json, errors). The text is None when there are errors. Reads results.json,
    disclosures.json, revisions.json and decisions.jsonl; the other files only to test the evidence."""
    root = pathlib.Path(root)
    cards = result_cards(root)
    disclosures = gate_validate.load_json(root / "records" / "disclosures.json")
    revisions, errors = read_revisions(root)
    errors += ["%s: %s: result card has no entry; run tools/new_revision.py" % (REVISIONS, c["id"])
               for c in cards if revisions and c["id"] not in revisions]
    lines, found = read_decisions(root)
    errors += found
    if errors:
        return None, errors
    bad, assigned = check_decisions(root, lines, revisions)
    if bad:
        return None, line_errors(bad)
    results = {c["id"] for c in cards}
    admitted = sorted(set(revisions) - results)
    out = card_statuses(cards, disclosures, revisions, assigned, admitted)
    text = json.dumps({"cards": out}, indent=1, sort_keys=True) + "\n"
    if LOCAL_PATH.search(text):
        return None, ["%s: a local path would be written into it" % STATUS]
    return text, []


def write_status(root):
    """Derive and write records/status.json; return the errors that prevented it."""
    text, errors = derive(root)
    if not errors:
        (pathlib.Path(root) / STATUS).write_bytes(text.encode("utf-8"))
    return errors
