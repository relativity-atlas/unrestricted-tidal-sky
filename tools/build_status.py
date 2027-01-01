#!/usr/bin/env python3
"""Write records/status.json (standard library only).

status.json is derived from results.json, disclosures.json, revisions.json and decisions.jsonl, and from
nothing else. Never edit it; record a decision with tools/decide.py and run this tool.

Every card gets "stated". Every card of the two papers gets "checked-as-disclosed", with the page and sentence
of that paper's disclosure. Every other status comes from a line of records/decisions.jsonl; its evidence is
tested by the rules in status_rules.py. A link between a script and a result (records/links.json) changes no status.
"""
import argparse
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import status_rules  # noqa: E402

REPO = Path(__file__).resolve().parent.parent


def main():
    argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter).parse_args()
    errors = status_rules.write_status(REPO)
    if errors:
        print("status.json was not written:\n  " + "\n  ".join(errors), file=sys.stderr)
        return 1
    cards = json.loads((REPO / status_rules.STATUS).read_text(encoding="utf-8"))["cards"]

    def count(name):
        return sum(any(e["status"] == name for e in c["status"]) for c in cards.values())

    print("status.json: %d cards, %d %s, %d replayed, %d disputed"
          % (len(cards), count(status_rules.DISCLOSED), status_rules.DISCLOSED, count("replayed"), count("disputed")))
    return 0


if __name__ == "__main__":
    sys.exit(main())
