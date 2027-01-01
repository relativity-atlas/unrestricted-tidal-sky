#!/usr/bin/env python3
"""Write records/checks.json: one entry per script of the deposited supplement (standard library only).

    /usr/bin/python3 tools/build_checks_index.py

Inputs: records/{scripts,results,links}.json and the record of the run of 2026-12-30 in records/check-runs/.
A script is related to a result card only by a link in records/links.json. The locations a description names
are kept as text; they relate nothing.
"""
import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
PREFIX = "checks/uts-supplement/"
REPLAY_DATE = "2026-12-30"
HEADINGS = ("What the script computes", "The statement of the paper it supports",
            "Conventions", "How to run it", "Versions of the reference run", "Run time")
LINK_FIELDS = ("card", "basis", "supports", "leaves_open", "kind")
KINDS = "Proposition|Theorem|Corollary|Lemma|Classification"
ARG = r"(?:~?\\(?:eq)?ref\{[^}]*\}|[\s~]*\([^)\n]{1,30}\)|[\s~]+(?:[A-M]\.\d+(?:\.\d+)*|\d+(?:\.\d+)*|[A-M]\b))"
LOCATION = re.compile(
    r"\b(?:(?:Tables?|Equations?|Appendix|Sections?|Sec\.|Figure|Fig\.|%s)%s"
    r"|Eqs?\.(?:%s|\s+(?:long|screen)\b))"
    r"|\b(?i:appendix|subsection|section|paragraph|proposition|theorem)\s+(?:\"[^\"]+\"|'[^']+')" % (KINDS, ARG, ARG))


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def squash(text):
    return " ".join(text.split())


def section_of(readme, heading):
    """The lines under one README heading, verbatim, up to the next known heading."""
    lines, out, on = readme.split("\n"), [], False
    for line in lines:
        if line.strip() in HEADINGS:
            on = line.strip() == heading
            continue
        if on:
            out.append(line)
    return "\n".join(out).strip("\n") or None


def summaries(readme):
    return {m.group(1): m.group(2).strip() for m in re.finditer(r"^([a-z0-9-]+)/\s{2,}(.*)$", readme, re.M)}


def relations(links, script_id):
    """The links of one script, in the order of records/links.json."""
    return [{k: link[k] for k in LINK_FIELDS} for link in links if link["script"] == script_id]


def environment(runs_dir):
    """Python and SymPy versions of the runs, only if records/check-runs/ records them."""
    path = runs_dir / "run-environment.json"
    if not path.is_file():
        return None
    found = read(path)
    return {"python": found["python"], "sympy": found["sympy"],
            "source": "records/check-runs/run-environment.json"}


def replay_of(run):
    equal = None
    if run.get("output_equal") == "yes":
        equal = "yes"
    elif run.get("equal_without_version_and_time_fields") is True and run.get("fields_removed"):
        equal = "yes after removing the fields " + ", ".join(run["fields_removed"])
    elif run.get("output_equal") == "no":
        equal = "no"
    return {"date": REPLAY_DATE, "exit": run.get("exit"), "seconds": run.get("seconds"), "output_equal": equal}


def build(repo):
    records = repo / "records"
    runs_dir = records / "check-runs"
    scripts = read(records / "scripts.json")
    cards = {c["id"] for c in read(records / "results.json")["cards"]}
    links = read(records / "links.json")["links"]
    runs = {r["script"]: r for r in read(runs_dir / "runs.json")}
    meta = {r["script"]: r for r in read(runs_dir / "scripts-meta.json")["scripts"]}
    lines = summaries(scripts["readme_text"])
    out = []
    for member in sorted(m["name"] for m in scripts["members"] if m["name"].endswith(".py")):
        _, folder, name = member.split("/")
        key = "%s/%s" % (folder, name)
        readme_name = "Supplemental-Material/%s/README.txt" % folder
        readme = scripts["folder_readmes"][readme_name]
        computes = section_of(readme, HEADINGS[0])
        supports = section_of(readme, HEADINGS[1])
        locations = []
        for text in (computes, supports):
            for m in LOCATION.finditer(text or ""):
                if squash(m.group(0)) not in locations:
                    locations.append(squash(m.group(0)))
        path = PREFIX + member
        assert hashlib.sha256((repo / path).read_bytes()).hexdigest() == meta[key]["sha256"], path
        option = meta[key].get("shipped_control_option")
        out.append({"id": folder, "path": path, "readme": PREFIX + readme_name, "summary": lines.get(folder),
                    "computes": computes, "supports": supports, "locations": locations,
                    "control_shipped": None if option is None else bool(option),
                    "replay": replay_of(runs.get(key, {})), "related": relations(links, folder)})
    known = {s["id"] for s in out}
    for link in links:
        if link["card"] not in cards or link["script"] not in known:
            raise ValueError("links.json names an unknown result or script: %s, %s" % (link["card"], link["script"]))
    data = {"replay_date": REPLAY_DATE, "scripts": out}
    if environment(runs_dir):
        data["environment"] = environment(runs_dir)
    return data


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.parse_args()
    try:
        data = build(REPO)
    except (ValueError, KeyError) as exc:
        print("checks.json was not written: %s" % exc, file=sys.stderr)
        return 1
    text = json.dumps(data, ensure_ascii=False, indent=1, sort_keys=True) + "\n"
    assert "/Us" "ers/" not in text, "local path in checks.json"
    (REPO / "records/checks.json").write_text(text, encoding="utf-8")
    without = sum(not s["related"] for s in data["scripts"])
    print("checks.json: %d scripts, %d with a link to a result, %d without"
          % (len(data["scripts"]), len(data["scripts"]) - without, without))
    return 0


if __name__ == "__main__":
    sys.exit(main())
