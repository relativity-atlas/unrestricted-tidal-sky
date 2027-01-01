#!/usr/bin/env python3
"""Validate result cards (records/) and contribution cards (contributions/). Standard library only.

usage: gate_validate.py                      validate the whole repository
       gate_validate.py .                    the same, when "." is the repository root
       gate_validate.py contributions/X ...  validate only these contribution folders

A whole-repository run also checks records/links.json against the result cards and the scripts (and that
records/checks.json carries the same links), records/decisions.jsonl, records/revisions.json and that records/status.json
is exactly what tools/build_status.py derives from them, and that RESULTS.md is what tools/build_results_index.py writes.

Prints a JSON report and exits 1 on any error. Nothing from a contribution is executed.
"""
import argparse
import json
import math
import os
import pathlib
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sys.modules.setdefault("gate_validate", sys.modules[__name__])  # status_rules imports this module by name
from atlas_slugs import cell_address, slug  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
NEGATIVE_FIXTURE = "EXAMPLE-rejected"  # in a whole-repository run this folder must be rejected
CONTRIBUTOR_STATUS = "stated"  # the only status a card may give itself
PLACEHOLDERS = {"none", "n/a", "na", "tbd", "-"}
PLAIN_NAME = re.compile(r"[A-Za-z0-9_][A-Za-z0-9._-]*")  # a file name that cannot be read as an option
FOLDER_NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9_-]*")  # the pattern of .github/workflows/gate.yml, job replay
UNREADABLE = (OSError, RecursionError, UnicodeError, ValueError)  # what reading a contributed file may raise
WEAK_PHRASES = ("obviously", "clearly", "it is well known")
ANNOTATIONS = {"$schema", "$id", "$comment", "title", "description"}
KEYWORDS = {"type", "required", "enum", "const", "minItems", "minLength", "minimum", "pattern",
            "additionalProperties", "properties", "items", "anyOf", "allOf", "if", "then", "else"}
TYPES = {"object": dict, "array": list, "string": str, "boolean": bool, "integer": int,
         "number": (int, float), "null": type(None)}


def is_type(value, name):
    if isinstance(value, bool) and name in ("integer", "number"):
        return False
    return isinstance(value, TYPES[name])


def check_schema(value, schema, path=""):
    """Return error strings for the subset of JSON Schema used in schema/."""
    unknown = set(schema) - KEYWORDS - ANNOTATIONS
    if unknown:
        raise ValueError("unsupported schema keyword(s): %s" % ", ".join(sorted(unknown)))
    at = path or "card"
    errors = []
    if "type" in schema:
        names = schema["type"] if isinstance(schema["type"], list) else [schema["type"]]
        if not any(is_type(value, n) for n in names):
            return ["%s: expected type %s" % (at, " or ".join(names))]
    if "enum" in schema and value not in schema["enum"]:
        errors.append("%s: value %r is not one of %s" % (at, value, schema["enum"]))
    if "const" in schema and value != schema["const"]:
        errors.append("%s: value must be %r" % (at, schema["const"]))
    if "anyOf" in schema and all(check_schema(value, s, path) for s in schema["anyOf"]):
        errors.append("%s: matches none of the allowed forms" % at)
    if isinstance(value, str):
        if len(value) < schema.get("minLength", 0):
            errors.append("%s: shorter than %d character(s) (minLength)" % (at, schema["minLength"]))
        if "pattern" in schema and not re.fullmatch(schema["pattern"], value):  # the whole string
            errors.append("%s: does not match pattern %s" % (at, schema["pattern"]))
    if is_type(value, "number") and "minimum" in schema and value < schema["minimum"]:
        errors.append("%s: below minimum %s" % (at, schema["minimum"]))
    if isinstance(value, list):
        if len(value) < schema.get("minItems", 0):
            errors.append("%s: fewer than %d item(s) (minItems)" % (at, schema["minItems"]))
        if "items" in schema:
            for i, item in enumerate(value):
                errors += check_schema(item, schema["items"], "%s[%d]" % (path, i))
    if isinstance(value, dict):
        props = schema.get("properties", {})
        for key in schema.get("required", []):
            if key not in value:
                errors.append("%s: missing required field '%s'" % (at, key))
        if schema.get("additionalProperties") is False:
            for key in value:
                if key not in props:
                    errors.append("%s: unknown field '%s' (additionalProperties)" % (at, key))
        for key, sub in props.items():
            if key in value:
                errors += check_schema(value[key], sub, "%s.%s" % (path, key) if path else key)
    for sub in schema.get("allOf", []):
        errors += check_schema(value, sub, path)
    if "if" in schema:
        branch = "then" if not check_schema(value, schema["if"], path) else "else"
        if branch in schema:
            errors += check_schema(value, schema[branch], path)
    return errors


def loads_strict(text):
    """JSON with one reading only: a key given twice (at any depth), NaN, Infinity, -Infinity and a number too
    large to be finite are refused with ValueError."""
    def no_duplicates(pairs):
        keys = [k for k, _ in pairs]
        if len(keys) != len(set(keys)):
            raise ValueError("duplicate key in JSON object")
        return dict(pairs)

    def no_constant(name):
        raise ValueError("%s is not a JSON value" % name)

    def finite(digits):
        number = float(digits)
        if not math.isfinite(number):
            raise ValueError("a number too large to be finite")
        return number

    return json.loads(text, object_pairs_hook=no_duplicates, parse_constant=no_constant, parse_float=finite)


def load_json(path):
    return loads_strict(pathlib.Path(path).read_text(encoding="utf-8"))


def is_placeholder(text):
    return str(text).strip().strip(".!").strip().lower() in PLACEHOLDERS or not str(text).strip()


def inside(folder, name):
    """A regular file named by a relative path that stays inside the folder."""
    p = pathlib.PurePosixPath(name)
    if p.is_absolute() or ".." in p.parts:
        return None
    target = folder / p
    return target if target.is_file() else None


def status_errors(card, root=ROOT):
    """A status written into a result card itself has no effect, so it may only be "stated"."""
    import status_rules
    errors = []
    log = card.get("status", [])
    for i, entry in enumerate(log if isinstance(log, list) else []):
        if not isinstance(entry, dict) or not isinstance(entry.get("status"), str):
            continue
        evidence = entry.get("evidence") if isinstance(entry.get("evidence"), dict) else {}
        for field in status_rules.missing_evidence(root, entry["status"], evidence):
            errors.append("status[%d]: '%s' needs evidence field '%s'" % (i, entry["status"], field))
        if entry["status"] != CONTRIBUTOR_STATUS:
            errors.append("status[%d]: '%s' written into a card has no effect; record it with tools/decide.py"
                          % (i, entry["status"]))
    return errors


def record_errors(root):
    """The decisions record, the revisions record, and status.json as derived from them."""
    import status_rules
    errors = status_rules.revision_errors(root)
    revisions = status_rules.read_revisions(root)[0]
    lines, found = status_rules.read_decisions(root)
    errors += found
    errors += status_rules.line_errors(status_rules.check_decisions(root, lines, revisions)[0])
    if errors and any(status_rules.CHANGED not in e for e in errors):
        return errors  # status.json cannot be derived from a broken record
    text, found = status_rules.derive(root)
    path = root / status_rules.STATUS
    if text is None:
        errors += found
    elif not path.is_file() or path.read_bytes() != text.encode("utf-8"):
        errors.append("records/status.json is a generated file and differs from what the decisions record yields "
                      "(run tools/build_status.py)")
    return errors


def link_errors(root, results):
    """records/links.json: known results and scripts, filled fields, no pair twice, the same as in checks.json."""
    import build_checks_index
    name = "records/links.json"
    try:
        data = load_json(root / name)
        index = load_json(root / "records" / "checks.json")["scripts"]
    except (OSError, ValueError, KeyError) as exc:
        return ["%s: the links or records/checks.json cannot be read (%s)" % (name, type(exc).__name__)]
    errors = ["%s: %s" % (name, e) for e in check_schema(data, load_json(root / "schema" / "link.schema.json"))]
    if errors:
        return errors
    cards = {c.get("id") for c in results if isinstance(c, dict)}
    scripts = {s["id"] for s in index}
    seen = set()
    for i, link in enumerate(data["links"]):
        where = "%s: links[%d]" % (name, i)
        if link["card"] not in cards:
            errors.append("%s: '%s' is not an existing result card" % (where, link["card"]))
        if link["script"] not in scripts:
            errors.append("%s: '%s' is not the id of a script in records/checks.json" % (where, link["script"]))
        if (link["card"], link["script"]) in seen:
            errors.append("%s: the pair %s, %s is listed twice" % (where, link["card"], link["script"]))
        seen.add((link["card"], link["script"]))
    if not errors and any(s.get("related") != build_checks_index.relations(data["links"], s["id"]) for s in index):
        errors.append("records/checks.json: its links differ from records/links.json "
                      "(run tools/build_checks_index.py)")
    return errors


def route_errors(root, results):
    """records/letter-routes.json: one entry per result of the Letter, and every formal file and line exists."""
    name = "records/letter-routes.json"
    if not (root / name).is_file():
        return ["%s: not present" % name] if (root / "formal" / "letter").is_dir() else []
    try:
        data = load_json(root / name)
        schema = load_json(root / "schema" / "letter-route.schema.json")
    except UNREADABLE as exc:
        return ["%s: the record or its schema cannot be read (%s)" % (name, type(exc).__name__)]
    errors = ["%s: %s" % (name, e) for e in check_schema(data, schema)]
    if errors:
        return errors
    ids = [r["id"] for r in data["results"]]
    wanted = [c.get("id") for c in results if isinstance(c, dict) and c.get("paper") == "letter"]
    if sorted(ids) != sorted(wanted):
        errors.append("%s: its ids are not exactly the Letter's results in records/results.json" % name)
    folder = root / "formal" / "letter"

    def lines_of(file, line, where):
        target = inside(folder, file)
        if target is None:
            errors.append("%s: no file formal/letter/%s" % (where, file))
            return None
        lines = target.read_text(encoding="utf-8").split("\n")
        if line > len(lines):
            errors.append("%s: formal/letter/%s has no line %d" % (where, file, line))
            return None
        return lines[line - 1]

    for result in data["results"]:
        steps = result["formal_steps"] + result.get("formal_steps_of_the_argument", {}).get("steps", [])
        for step in steps:
            where = "%s: %s: %s" % (name, result["id"], step["declaration"])
            short = step["declaration"].rsplit(".", 1)[1]
            for file, line, word in ((step["file"], step["line"], short),
                                     (step["statement_file"], step["statement_line"], short + "_statement")):
                text = lines_of(file, line, where)
                if text is not None and not re.search(r"^(?:theorem|lemma|def)\s+%s(?![\w'])" % re.escape(word), text):
                    errors.append("%s: formal/letter/%s line %d does not declare %s" % (where, file, line, word))
    return errors


def witness_errors(root, results):
    """records/witnesses.json: the schema, unique ids, known result cards and existing repository paths."""
    name = "records/witnesses.json"
    if not (root / name).is_file():
        return []
    try:
        data = load_json(root / name)
        schema = load_json(root / "schema" / "witness.schema.json")
    except UNREADABLE as exc:
        return ["%s: the record or its schema cannot be read (%s)" % (name, type(exc).__name__)]
    errors = ["%s: %s" % (name, e) for e in check_schema(data, schema)]
    if errors:
        return errors
    cards = {c.get("id") for c in results if isinstance(c, dict)}
    seen = set()
    for entry in data["entries"]:
        where = "%s: %s" % (name, entry["id"])
        if entry["id"] in seen:
            errors.append("%s: the id is used twice" % where)
        seen.add(entry["id"])
        for use in entry["uses"]:
            errors += ["%s: '%s' is not an existing result card" % (where, r) for r in use["results"]
                       if r not in cards]
        for calculation in entry["calculations"]:
            if calculation["where"] != "repository":
                continue
            path = pathlib.PurePosixPath(calculation["path"])
            if path.is_absolute() or ".." in path.parts or not (root / path).exists():
                errors.append("%s: no path %s in the repository" % (where, calculation["path"]))
    return errors


def command_errors(command, script, where):
    if not (isinstance(command, list) and len(command) >= 2 and all(isinstance(c, str) for c in command)):
        return []  # the schema reports the shape
    if command[0] != "python3" or command[1] != script or command[1].startswith("-"):
        return ["%s: must be [\"python3\", <check.script>, arguments...]: the second element is the script file, "
                "never an option such as -c or -m" % where]
    return []


def contribution_rules(card, folder, known_results, known_cells, legacy_cells=None, judge_fields=True):
    """judge_fields=False leaves the names in differs_in to the replay, which reports them control by control."""
    errors, warnings = [], []
    legacy_cells = legacy_cells or {}
    if not isinstance(card, dict):
        return errors, warnings
    log = card.get("status")
    for i, entry in enumerate(log if isinstance(log, list) else []):
        if isinstance(entry, dict) and "status" in entry and entry["status"] != CONTRIBUTOR_STATUS:
            errors.append("status[%d]: a contribution cannot give itself '%s'; a card may carry no status or "
                          "'%s' only. Every other status is assigned outside the card, by the gate run or the "
                          "maintainer" % (i, entry["status"], CONTRIBUTOR_STATUS))
    for i, src in enumerate(card.get("sources") or []):
        if isinstance(src, dict) and src.get("role") == "premise" and is_placeholder(src.get("locator", "")):
            errors.append("sources[%d]: a premise source needs a locator" % i)
    for i, ctl in enumerate(card.get("controls") or []):
        if isinstance(ctl, dict) and is_placeholder(ctl.get("reason_it_must_fail", "")):
            errors.append("controls[%d]: a control needs a reason why it must fail" % i)
    if "limits" in card and is_placeholder(card["limits"]):
        errors.append("limits: placeholder text is not a statement of what is not checked")
    if "falsifier" in card and is_placeholder(card["falsifier"]):
        errors.append("falsifier: placeholder text is not a falsifier")
    statement = str(card.get("statement", "")).lower()
    for phrase in WEAK_PHRASES:
        if re.search(r"\b%s\b" % phrase, " ".join(statement.split())):
            warnings.append("statement: contains '%s'" % phrase)
    ai = card.get("ai_use")
    if isinstance(ai, dict) and ai.get("used") is True and is_placeholder(ai.get("verified_how", "")):
        errors.append("ai_use: verified_how is required when AI tools were used")
    if card.get("licence_agreement") is False:
        errors.append("licence_agreement: the contributor has not agreed to the repository's licence")
    targets = [t for t in card.get("targets") or [] if isinstance(t, str)]
    for t in targets:
        if t in legacy_cells:
            warnings.append("targets: '%s' is a deprecated cell address; use '%s'" % (t, legacy_cells[t]))
        elif t not in known_results and t not in known_cells:
            errors.append("targets: '%s' is not an existing result card or open cell" % t)
    if card.get("kind") == "answer-to-open-question" and not any(t in known_cells or t in legacy_cells for t in targets):
        errors.append("targets: an answer to an open question names at least one open cell")

    if any(p.is_symlink() for p in folder.rglob("*")):
        errors.append("folder: symbolic links are not allowed")
    def find(field, name):
        if not PLAIN_NAME.fullmatch(name):
            errors.append("%s: must be a plain file name inside the folder (letters, digits, '.', '_' and '-', "
                          "not starting with '.' or '-')" % field)
        try:
            target = inside(folder, name)
        except (OSError, ValueError) as exc:
            errors.append("%s: unreadable (%s)" % (field, type(exc).__name__))
            return None
        if not target:
            errors.append("%s: file not found in the contribution folder" % field)
        return target

    if isinstance(card.get("argument"), str):
        target = find("argument", card["argument"])
        if target and not target.is_symlink():
            try:
                text = target.read_bytes().decode("utf-8-sig")
            except UnicodeError:
                errors.append("argument: %s is not UTF-8 text" % card["argument"])
            except OSError as exc:
                errors.append("argument: %s is unreadable (%s)" % (card["argument"], type(exc).__name__))
            else:
                if not text.strip():
                    errors.append("argument: %s holds no text; the argument must be written out" % card["argument"])
    check = card.get("check")
    if isinstance(check, dict):
        script = check.get("script")
        if isinstance(script, str):
            find("check.script", script)
        fields = check.get("compare_fields")
        if isinstance(fields, list) and "values" not in fields:
            errors.append("check.compare_fields: must include \"values\": the check's own values are always compared")
        values = None
        expected = check.get("expected_record")
        if isinstance(expected, str):
            target = find("check.expected_record", expected)
            if target:
                try:
                    record = load_json(target)
                except UNREADABLE as exc:
                    errors.append("check.expected_record: unreadable (%s)" % type(exc).__name__)
                else:
                    if not isinstance(record, dict) or record.get("STATUS") != "PASS":
                        errors.append("check.expected_record: STATUS must be \"PASS\"")
                    values = record.get("values") if isinstance(record, dict) else None
                    if not isinstance(values, dict):
                        errors.append("check.expected_record: needs an object 'values'")
        commands = [("check.command", check.get("command"))]
        for i, ctl in enumerate(card.get("controls") or []):
            if not isinstance(ctl, dict):
                continue
            commands.append(("controls[%d].command" % i, ctl.get("command")))
            if judge_fields and isinstance(values, dict):
                errors += ["controls[%d].differs_in: '%s' is not a field of the expected record's values" % (i, f)
                           for f in ctl.get("differs_in") or [] if isinstance(f, str) and f not in values]
        for where, command in commands:
            errors += command_errors(command, script, where)
            for word in command[2:] if isinstance(command, list) else []:
                # an argument that names a file; os.path.isfile is False for a name that cannot be looked up
                if isinstance(word, str) and not PLAIN_NAME.fullmatch(word) and os.path.isfile(
                        os.path.join(str(folder), word)):
                    errors.append("%s: the file argument %r must be a plain file name inside the folder"
                                  % (where, word))
    return errors, warnings


def cards_in(data, key):
    """records files are either a list of cards or an object holding the list under `key` or 'cards'."""
    if isinstance(data, dict):
        data = data.get(key, data.get("cards"))
    return data if isinstance(data, list) else None


def legacy_cell_id(cell):
    """The form the gate used before: the explicit id, else <domain>-<question> with the question as written."""
    return slug(cell.get("id") or "%s-%s" % (cell.get("domain", ""), cell.get("question", "")))


def known_targets(root, errors, warnings):
    results, cells = [], []
    for name, key in (("results.json", "results"), ("open.json", "cells")):
        path = root / "records" / name
        if not path.is_file():
            warnings.append("records/%s: not present" % name)
            continue
        try:
            cards = cards_in(load_json(path), key)
        except ValueError as exc:
            errors.append("records/%s: %s" % (name, exc))
            continue
        if cards is None:
            errors.append("records/%s: no list of cards found" % name)
        elif name == "results.json":
            results = cards
        else:
            cells = cards
    return results, cells


def validate(root=ROOT, folders=None, judge_fields=True):
    root = pathlib.Path(root)
    errors, warnings, checked = [], [], []
    results, open_cells = known_targets(root, errors, warnings)
    open_schema = load_json(root / "schema" / "open.schema.json")
    result_schema = load_json(root / "schema" / "result.schema.json")
    contribution_schema = load_json(root / "schema" / "contribution.schema.json")
    ids = {}

    def claim_id(card, where):
        if isinstance(card, dict) and isinstance(card.get("id"), str):
            if card["id"] in ids:
                errors.append("%s: id '%s' is already used by %s" % (where, card["id"], ids[card["id"]]))
            ids.setdefault(card["id"], where)

    for i, card in enumerate(results):
        where = "records/results.json[%d]" % i
        if isinstance(card, dict):
            where += " (%s)" % card.get("id")
            if card.get("id") != "%s-%s-%s" % (card.get("paper"), card.get("kind"), card.get("number")):
                warnings.append("%s: id is not <paper>-<kind>-<number>" % where)
        claim_id(card, where)
        errors += ["%s: %s" % (where, e) for e in check_schema(card, result_schema) + (status_errors(card, root) if isinstance(card, dict) else [])]
        checked.append(where)

    cells, legacy = set(), {}
    for i, cell in enumerate(open_cells):
        where = "records/open.json[%d]" % i
        errors += ["%s: %s" % (where, e) for e in check_schema(cell, open_schema)]
        if isinstance(cell, dict):
            address = cell_address(cell)
            claim_id({"id": address}, where)
            cells.add(address)
            if legacy_cell_id(cell) != address:
                legacy[legacy_cell_id(cell)] = address
        checked.append(where)

    whole = folders is None
    if whole:
        base = root / "contributions"
        folders = sorted(p for p in base.iterdir() if p.is_dir()) if base.is_dir() else []
    known_results = {c["id"] for c in results if isinstance(c, dict) and isinstance(c.get("id"), str)}
    negative = None
    folders = [pathlib.Path(f) for f in folders]
    base = root / "contributions"
    if not whole and any(pathlib.Path(os.path.abspath(f)).parent.resolve() == base.resolve() for f in folders):
        # an id used by another folder under contributions/ is reported for a single folder too
        here = {f.resolve() for f in folders}
        for other in sorted(p for p in base.iterdir() if p.is_dir() and p.resolve() not in here):
            try:
                card = load_json(other / "card.json")
            except UNREADABLE:
                continue  # reported when that folder, or the whole repository, is validated
            if isinstance(card, dict) and isinstance(card.get("id"), str):
                ids.setdefault(card["id"], "contributions/%s" % other.name)
    for folder in folders:
        where = "contributions/%s" % pathlib.Path(os.path.abspath(folder)).name
        if folder.is_symlink():
            errors.append("%s: folder: symbolic links are not allowed" % where)
            continue
        try:
            card = load_json(folder / "card.json")
            json.dumps(card, ensure_ascii=False).encode("utf-8")  # a lone surrogate cannot be pinned or shown
        except UNREADABLE as exc:
            errors.append("%s: card.json unreadable (%s)" % (where, type(exc).__name__))
            continue
        try:
            found = check_schema(card, contribution_schema)
            rule_errors, rule_warnings = [], []
            if not any(": expected type " in e for e in found):  # the rules need the types the schema names
                rule_errors, rule_warnings = contribution_rules(card, folder, known_results, cells, legacy,
                                                                judge_fields)
        except UNREADABLE as exc:
            errors.append("%s: unreadable (%s)" % (where, type(exc).__name__))
            continue
        found += rule_errors
        if not FOLDER_NAME.fullmatch(where.split("/", 1)[1]):
            found.append("folder: the folder name must consist of letters, digits, hyphens and underscores and start "
                         "with a letter or digit")
        claim_id(card, where)
        checked.append(where)
        warnings += ["%s: %s" % (where, w) for w in rule_warnings]
        if whole and folder.name == NEGATIVE_FIXTURE:
            negative = {"folder": where, "rejected_with": found}
            if not found:
                errors.append("%s: this example must be rejected, and it was not" % where)
            continue
        errors += ["%s: %s" % (where, e) for e in found]
    if whole:
        errors += link_errors(root, results)
        errors += route_errors(root, results)
        errors += witness_errors(root, results)
        errors += record_errors(root)
        import build_results_index  # here, so that a single-folder run needs nothing of story/
        stale = build_results_index.problem(root)
        errors += [stale] if stale else []
    else:
        import status_rules
        errors += status_rules.revision_errors(root, folders)
    return {"STATUS": "FAIL" if errors else "PASS", "checked": checked, "errors": errors,
            "warnings": warnings, "negative_example": negative}


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("folders", nargs="*", metavar="contributions/X")
    ap.add_argument("--before-replay", action="store_true",
                    help="leave out the errors that only a new revision repairs (the lines that begin with "
                         "records/revisions.json), so that a changed admitted folder can be replayed")
    args = ap.parse_args(argv)
    names = args.folders
    if any(pathlib.Path(n).resolve() == ROOT for n in names):
        if len(names) > 1:
            ap.error("give either the repository root or contribution folders, not both")
        names = []
    for n in names:
        if not (pathlib.Path(n) / "card.json").is_file():
            ap.error("'%s' is not a contribution folder (no card.json); run without arguments to validate "
                     "the whole repository" % n)
    report = validate(ROOT, names or None)
    if args.before_replay:  # the same lines tools/gate_replay.py leaves out before it runs a check
        import status_rules
        report["errors"] = [e for e in report["errors"] if not e.startswith(status_rules.REVISIONS + ": ")]
    print(json.dumps(report, indent=2))
    return 1 if report["errors"] else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
