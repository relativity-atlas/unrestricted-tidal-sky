#!/usr/bin/env python3
"""Write RESULTS.md, the index of the numbered results in the repository. Standard library only.

usage: build_results_index.py          write RESULTS.md from records/results.json and story/subjects.json
       build_results_index.py --check  write nothing; exit 1 if RESULTS.md differs from what would be written

tools/gate_validate.py calls problem() in a run over the whole repository. The rules of story/subjects.json are
checked by tools/build_site.py, not here.
"""
import argparse
import json
import pathlib
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import texhtml  # noqa: E402
from build_site import PAPERS  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parent.parent
NAME = "RESULTS.md"
PAGE = "https://relativityatlas.org/results/%s/"
INTRO = ("This file lists the numbered results of the two papers with their titles and subjects. It is generated from "
         "`records/results.json` and `story/subjects.json` by `tools/build_results_index.py` and must not be edited "
         "by hand. The titles and subjects are labels of this site, not of the papers; the paper's own heading stands beside each title.")
SOURCES = ("records/results.json", "story/subjects.json")


def md(text):
    """Plain text as Markdown on one line: nothing in it can end a table cell or start markup."""
    return re.sub(r"([\\`*_\[\]<>|])", r"\\\1", " ".join(str(text).split()))


def render(root=ROOT):
    """The text RESULTS.md must have."""
    root = pathlib.Path(root)
    cards, data = (json.loads((root / n).read_text(encoding="utf-8")) for n in SOURCES)
    cards = cards["cards"]
    names = {s["id"]: s["name"] for s in data["subjects"]}
    labels = {c["id"]: "[%s %s %s](%s)" % (PAPERS[c["paper"]]["short"], c["kind"].title(), c["number"], PAGE % c["id"])
              for c in cards}
    out = ["# Numbered results", "", INTRO]
    for key, paper in PAPERS.items():
        out += ["", "## %s" % md(paper["title"]), "",
                "| Result | Title | Subjects | Paper\u2019s heading, section and page |", "|---|---|---|---|"]
        for c in cards:
            if c["paper"] != key:
                continue
            entry = data["results"][c["id"]]
            heading = texhtml.title_text(c.get("title") or "")
            place = "\u00a7%s, p. %d" % ((c.get("section") or {}).get("number", ""), c["pdf_page"])
            out.append("| %s | %s | %s | %s |" % (
                labels[c["id"]], md(entry["title"]), md("; ".join(names[s] for s in entry["subjects"])),
                md(", ".join(x for x in (heading, place) if x))))
    out += ["", "## By subject"]
    for s in data["subjects"]:
        out += ["", "### %s" % md(s["name"]), ""]
        out += ["- %s: %s" % (labels[c["id"]], md(data["results"][c["id"]]["title"]))
                for c in cards if s["id"] in data["results"][c["id"]]["subjects"]]
    return "\n".join(out) + "\n"


def problem(root=ROOT):
    """None if RESULTS.md is what render() gives, else one line that names the file."""
    try:
        wanted = render(root).encode("utf-8")
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
        return "%s: cannot be generated from %s (%s: %s)" % (NAME, " and ".join(SOURCES), type(exc).__name__, exc)
    try:
        found = (pathlib.Path(root) / NAME).read_bytes()
    except OSError:
        return "%s: missing; run tools/build_results_index.py" % NAME
    if found != wanted:
        return "%s: differs from what tools/build_results_index.py writes; run it again" % NAME
    return None


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true", help="compare only")
    if ap.parse_args(argv).check:
        found = problem()
        print(found or "%s is up to date" % NAME)
        return 1 if found else 0
    (ROOT / NAME).write_bytes(render().encode("utf-8"))
    print("wrote %s" % NAME)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
