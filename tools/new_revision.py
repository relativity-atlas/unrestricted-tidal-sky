#!/usr/bin/env python3
"""Record a new revision of a card in records/revisions.json (standard library only).

    tools/new_revision.py CARD --reason "..." [--date YYYY-MM-DD] [--replay RECORD]

CARD is a result id, the id of a contribution card, or a contributions/<folder> path. Run it after the wording
has changed, or, for an admitted contribution, after any file of its folder has changed; the superseded wording stays in the earlier entry, with the reason for the change. For a
contribution with no entry yet it writes revision 1: that is the act of admission. Folders named EXAMPLE-*
can never be admitted.

Every revision of a contribution, the admission and each later one, requires --replay RECORD: a file inside the
repository written by tools/gate_replay.py --out, made with --commit and the 40 hexadecimal digits of the commit
replayed. The record must show STATUS PASS for this card id, a main run with exit 0 that compared exactly the
fields the card requires, no problems, every control of the card failing in the way the card says, and the
checksums of the check script and of the folder as they are in the tree. Revision 1 stores the block
"admitted_on", a later revision "replayed_on" (record_path, commit, script_sha256, folder_sha256). The folder of
an admitted contribution is frozen at its latest block: the validator checks that record again from then on, so
it stays in the repository, and any change in the folder needs a new revision, also when no wording changed.
Result cards take no --replay.

What is pinned (sha256 over the canonical JSON): for a result card "statement_tex" and "macros", an object
name -> {args, body} with the bodies, from records/macros.json and for the card's paper, of exactly the macros
named in the card's "macros_used"; for a contribution "kind", "title", "statement", "hypotheses", "held_fixed",
"targets", "sources", "limits", "falsifier", "ai_use" and "contributor".

A status assigned on an earlier revision is no longer in force afterwards; it moves to the card's history.
An open dispute is the exception: it stays in force until it is lifted with a reason (tools/decide.py, naming
the revision it was raised on). records/status.json is rebuilt.
"""
import argparse
import datetime
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import gate_validate  # noqa: E402
import status_rules  # noqa: E402

REPO = Path(__file__).resolve().parent.parent


def refuse(message):
    print("refused; nothing was written: " + message, file=sys.stderr)
    return 1


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("card", metavar="CARD")
    ap.add_argument("--reason", required=True, help="why the wording or the folder changed (or \"admitted\" and on what)")
    ap.add_argument("--date", default="", help="YYYY-MM-DD (default: today)")
    ap.add_argument("--replay", metavar="RECORD", help="required for every revision of a contribution, not taken for "
                    "a result card: a passing replay record of the folder as it is, inside the repository, written by "
                    "tools/gate_replay.py --out")
    args = ap.parse_args(argv)
    date = args.date or datetime.date.today().isoformat()
    if not args.reason.strip():
        return refuse("the reason is empty")
    if status_rules.LOCAL_PATH.search(args.reason):
        return refuse("a local path does not belong in the record")
    if not status_rules.valid_date(date):
        return refuse("--date must be a date in the form YYYY-MM-DD")

    results = {c["id"]: c for c in status_rules.result_cards(REPO)}
    folders = status_rules.contribution_folders(REPO)
    cid, folder = args.card, None
    if cid not in results:
        folder = folders.get(cid)
        if folder is None:
            path = Path(args.card)
            path = path if path.is_dir() else REPO / args.card
            if path.is_symlink():
                return refuse("a contribution folder that is a symbolic link is not accepted")
            if path.name.startswith("EXAMPLE-"):
                return refuse("an example folder can never be admitted")
            folder = next((f for f in folders.values() if f.resolve() == path.resolve()), None)
            if folder is None:
                return refuse("no result card and no contribution folder is called %r" % args.card)
            cid = gate_validate.load_json(folder / "card.json")["id"]
        if folder.is_symlink():
            return refuse("a contribution folder that is a symbolic link is not accepted")
        if folder.name.startswith("EXAMPLE-"):
            return refuse("an example folder can never be admitted")
        if cid in results:
            return refuse("the id %r of this contribution is the id of a result card" % cid)

    path = REPO / status_rules.REVISIONS
    revisions, errors = status_rules.read_revisions(REPO)
    if errors:
        return refuse("; ".join(errors))
    entries = revisions.get(cid, [])
    card = results[cid] if folder is None else gate_validate.load_json(folder / "card.json")
    try:
        content = status_rules.content_of(card, folder is None, status_rules.macro_table(REPO))
        digest = status_rules.content_hash(content)
    except UnicodeError:
        return refuse("the card of %r holds text that cannot be encoded as UTF-8" % cid)
    # a contribution with unchanged wording still takes a revision when its folder or its replay record no longer
    # holds: check, controls, expected record and argument are files of the folder, not pinned fields
    if entries and entries[-1]["sha256"] == digest and (
            folder is None or not status_rules.admitted_errors(REPO, cid, entries)):
        return refuse("the wording of %s is unchanged since revision %d%s"
                      % (cid, len(entries), "" if folder is None else ", and so is the folder that was replayed"))
    if folder is not None:
        found = [e for e in gate_validate.validate(REPO, [folder])["errors"]
                 if not e.startswith(status_rules.REVISIONS + ": ")]  # what this revision is there to repair
        if found:
            return refuse("the contribution does not validate: " + "; ".join(found))
    if folder is None and args.replay is not None:
        return refuse("--replay belongs to a contribution; a result card takes none")
    block = None
    if folder is not None:
        if args.replay is None:
            what = "revision %d" % (len(entries) + 1) if entries else "admission"
            return refuse("%s of %s needs --replay RECORD, a passing replay record of its check "
                          "(tools/gate_replay.py --out)" % (what, cid))
        given = Path(args.replay)
        given = (given if given.is_file() else REPO / args.replay).resolve()
        if REPO not in given.parents:
            return refuse("replay record: not a file inside the repository")
        name = given.relative_to(REPO).as_posix()
        failed = status_rules.admission_errors(REPO, cid, name)
        if failed:
            return refuse("%s (record %s)" % (failed[0], name))
        record = gate_validate.load_json(given)
        block = {"record_path": name}
        block.update({k: record[k] for k in ("commit", "script_sha256", "folder_sha256")})

    lines = status_rules.read_decisions(REPO)[0]
    standing = [a["line"] for a in status_rules.check_decisions(REPO, lines, revisions)[1]
                if a["line"]["card"] == cid and a["lift"] is None
                and status_rules.in_force_at(a["line"], len(entries))]
    moved = [x["status"] for x in standing if x["status"] != "disputed"]
    revisions[cid] = entries + [{"revision": len(entries) + 1, "sha256": digest, "date": date,
                                 "reason": args.reason, "content": content}]
    if block:
        revisions[cid][-1]["replayed_on" if entries else "admitted_on"] = block
    path.write_text(json.dumps({"cards": revisions}, ensure_ascii=False, indent=1, sort_keys=True) + "\n",
                    encoding="utf-8")
    print("%s: revision %d recorded" % (cid, len(entries) + 1))
    if moved:
        print("no longer in force, now in the history of the card: %s. Assign again what still applies."
              % ", ".join(moved))
    for line in standing:
        if line["status"] == "disputed":
            print("disputed stays in force (raised on revision %d). Only a lift with a reason ends it: "
                  "tools/decide.py --action lift --revision %d" % (line["revision"], line["revision"]))
    errors = status_rules.write_status(REPO)
    if errors:
        print("records/status.json was not rebuilt:\n  " + "\n  ".join(errors), file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
