#!/usr/bin/env python3
"""Append one decision to records/decisions.jsonl. This is the only writer of that file (standard library only).

A decision assigns a status to one revision of a card, or lifts an assigned status. The line is tested by the
same rules as the validator's and refused if they reject it. records/status.json is then rebuilt, and the
line is printed. Lines are never changed or removed; to take a status back, lift it.

Evidence keys by status (schema/status.json):
  disputed           issue_id (the https:// address of the open issue)
  withdrawn          reason, successor_id (a card id, or none)
  read-by-human      reader, date, scope
  formally-checked   file, theorem, premises_not_formalized
  second-engine      script, record_path
  replayed           record_path, commit, scope; for a run of a deposited script also script (its id in
                     records/checks.json) and, if the controls are in another file, controls_path
A lift may carry evidence keys too. If more than one standing assignment of the status matches it, the lift is
refused and they are listed: give an evidence key that only one of them has (for disputed, issue_id). An
assignment with the same evidence as a standing one is refused.
A dispute stays in force when the wording changes. To lift it then, name the revision it was raised on with
--revision.

example:
  tools/decide.py --card uts-proposition-14 --action assign --status disputed \
      --evidence issue_id=https://github.com/OWNER/NAME/issues/1 --by maintainer
"""
import argparse
import datetime
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import status_rules  # noqa: E402

REPO = Path(__file__).resolve().parent.parent


def refuse(messages):
    print("refused; nothing was written:\n  " + "\n  ".join(messages), file=sys.stderr)
    return 1


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--card", required=True, help="a result id, or the id of an admitted contribution")
    ap.add_argument("--revision", type=int, help="revision the decision is about (default: the current one)")
    ap.add_argument("--action", required=True, choices=("assign", "lift"))
    ap.add_argument("--status", required=True,
                    help="replayed, second-engine, formally-checked, read-by-human, disputed or withdrawn")
    ap.add_argument("--evidence", action="append", default=[], metavar="KEY=VALUE", help="may be repeated")
    ap.add_argument("--reason", default="", help="required to lift, and for withdrawn")
    ap.add_argument("--by", required=True, help="who decides")
    ap.add_argument("--date", default="", help="YYYY-MM-DD (default: today)")
    args = ap.parse_args(argv)
    evidence = {}
    for item in args.evidence:
        key, sep, value = item.partition("=")
        if not sep or not key or key in evidence:
            return refuse(["--evidence %r: give each key once, as KEY=VALUE" % item])
        evidence[key] = value
    revisions, errors = status_rules.read_revisions(REPO)
    lines, found = status_rules.read_decisions(REPO)
    if errors or found:
        return refuse(errors + found)
    current = len(revisions.get(args.card, []))
    if not current:
        return refuse(["card '%s' does not exist (a result card or an admitted contribution)" % args.card])
    line = {"date": args.date or datetime.date.today().isoformat(), "card": args.card,
            "revision": current if args.revision is None else args.revision, "action": args.action,
            "status": args.status, "evidence": evidence, "reason": args.reason, "by": args.by}
    number = len(lines) + 1
    bad = [e for n, e in status_rules.check_decisions(REPO, lines + [(number, line)], revisions)[0] if n == number]
    if args.action == "assign" and line["revision"] != current:
        bad.append("a status is assigned to the current revision only (%d)" % current)
    if bad and args.action == "lift" and args.status == "disputed" and args.revision is None:
        older = sorted({x["revision"] for _, x in lines if isinstance(x, dict) and x.get("card") == args.card
                        and x.get("status") == "disputed" and x.get("revision") != current})
        bad += ["a dispute raised on revision %s is lifted with --revision %s" % (n, n) for n in older]
    if bad:
        return refuse(bad)
    path = REPO / status_rules.DECISIONS
    old = path.read_bytes()
    text = json.dumps(line, ensure_ascii=False)
    with open(path, "ab") as handle:
        handle.write((b"\n" if old and not old.endswith(b"\n") else b"") + (text + "\n").encode("utf-8"))
    print(text)
    errors = status_rules.write_status(REPO)
    if errors:
        print("the line is written; records/status.json was not rebuilt:\n  " + "\n  ".join(errors), file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
