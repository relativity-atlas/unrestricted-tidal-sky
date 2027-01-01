#!/usr/bin/env python3
"""Replay the check and the must-fail controls of one contribution. Standard library only.

usage: gate_replay.py contributions/X                          list what would be executed, exit 2
       gate_replay.py contributions/X --i-have-read-the-code [--commit SHA] [--out record.json]

Exit 0: the check reproduces its expected record and every control fails as its card says: it ends with the
exit code the card gives, reports FAIL, returns every field of the expected record's values, and changes the
fields named in differs_in. Exit 1: otherwise.
The output of every run must be one JSON object with one reading only: a key given twice, NaN, Infinity,
-Infinity or a number too large to be finite is refused. Folders missing on the way to --out are created inside
the repository only.
The script is run as ./<name>, so that its name is never read as an interpreter option.
This is not a sandbox. Read the code first.
"""
import argparse
import hashlib
import json
import os
import pathlib
import platform
import shutil
import signal
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import gate_validate  # noqa: E402
import status_rules  # noqa: E402

NETWORK_NOTE = ("NOTE: this script cannot block network access. "
                "Network isolation must come from the CI runner.")
MAX_MINUTES = 60


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def argv_of(command, script):
    """What is executed for a command of a card, or None if its second element is not the check script."""
    if not (isinstance(script, str) and isinstance(command, list) and len(command) >= 2 and command[1] == script
            and all(isinstance(c, str) for c in command)):
        return None
    return [sys.executable, "-B", "-s", "./" + script] + command[2:]


def run_once(folder, argv, minutes):
    """Run one command in a fresh temporary copy of the folder with a stripped environment."""
    env = {"PATH": os.environ.get("PATH", os.defpath), "LANG": os.environ.get("LANG", "C.UTF-8"),
           "PYTHONHASHSEED": "0"}
    with tempfile.TemporaryDirectory(prefix="gate-") as tmp:
        copy = pathlib.Path(tmp) / "contribution"
        shutil.copytree(folder, copy, symlinks=True, ignore=shutil.ignore_patterns("__pycache__"))
        with open(pathlib.Path(tmp) / "stdout", "w+b") as out:
            start = time.monotonic()
            proc = subprocess.Popen(argv, cwd=copy, env=env,
                                    stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.DEVNULL,
                                    start_new_session=True)
            try:
                code = proc.wait(timeout=minutes * 60)
            except subprocess.TimeoutExpired:
                code = "timeout"
            finally:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError):
                    pass
                proc.wait()
            seconds = round(time.monotonic() - start, 3)
            out.seek(0)
            raw = out.read()
    record, why = None, "stdout is not one JSON object"
    try:
        record = gate_validate.loads_strict(raw.decode("utf-8"))
    except RecursionError:
        why += " (nested too deeply)"
    except json.JSONDecodeError:
        pass
    except ValueError as exc:
        why += " (%s)" % exc
    return code, seconds, raw, record if isinstance(record, dict) else None, why


def canonical(value):
    return json.dumps(value, sort_keys=True)


def comparable(value):
    """Canonical text in which equal numbers written differently (2 and 2.0) are the same."""
    def number(text):
        x = float(text)
        return int(x) if x.is_integer() else x
    return canonical(json.loads(canonical(value), parse_float=number))


def judge_control(ctl, code, record, why, expected, minutes):
    """Why this run is not the failure the card describes, and which fields of values differ."""
    if code == "timeout":
        return ["did not finish within %s minute(s)" % minutes], []
    found, observed = [], []
    if code != ctl["exit"]:
        found.append("ended with exit code %s, but the card says %s" % (code, ctl["exit"]))
    want = expected.get("values")
    if not isinstance(want, dict):
        found.append("the expected record has no object 'values', so the control cannot be judged")
        want = None
    else:
        found += ["differs_in names field '%s', which does not exist in the expected record's values" % f
                  for f in ctl["differs_in"] if f not in want]
    if record is None:
        return found + [why], observed
    if record.get("STATUS") != "FAIL":
        found.append("record STATUS is %r, required \"FAIL\"" % (record.get("STATUS"),))
    if want is None:
        return found, observed
    got = record.get("values", {})  # no values at all: every expected field is lacking
    if not isinstance(got, dict):
        return found + ["the control did not complete: values is not an object"], observed
    for words, names in (("lacks", set(want) - set(got)), ("has extra", set(got) - set(want))):
        if names:
            found.append("the control did not complete: values %s %s"
                         % (words, ", ".join("'%s'" % n for n in sorted(names))))
    observed = sorted(f for f in set(want) & set(got) if comparable(want[f]) != comparable(got[f]))
    found += ["field '%s' is unchanged: the control did not change what it says it changes" % f
              for f in ctl["differs_in"] if f in want and f in got and f not in observed]
    return found, observed


def replay(folder, commit="COMMIT-NOT-RECORDED"):
    if pathlib.Path(folder).is_symlink():
        return {"STATUS": "FAIL", "problems": ["refused: the contribution folder is a symbolic link"]}
    folder = pathlib.Path(folder).resolve()
    report = gate_validate.validate(gate_validate.ROOT, [folder], judge_fields=False)
    # what only a new revision repairs must not block the replay that the new revision needs
    errors = [e for e in report["errors"] if not e.startswith(status_rules.REVISIONS + ": ")]
    if errors:
        return {"STATUS": "FAIL", "problems": ["card does not validate"] + errors}
    card = gate_validate.load_json(folder / "card.json")
    check = card["check"]
    minutes = min(check["runtime_minutes_max"], MAX_MINUTES)
    expected = gate_validate.load_json(folder / check["expected_record"])
    fields = status_rules.compared_fields(check)
    problems = []
    argvs = [argv_of(c.get("command"), check["script"]) for c in [check] + card["controls"]]
    if None in argvs:
        return {"STATUS": "FAIL", "problems": ["refused: nothing was run, because the second element of a command "
                                               "is not check.script"]}
    folder_digest = status_rules.folder_sha256(folder)

    code, seconds, raw, record, why = run_once(folder, argvs[0], minutes)
    if code != 0:
        problems.append("check: exit %s" % code)
    if record is None:
        problems.append("check: " + why)
    else:
        for f in fields:
            if f not in expected or f not in record or canonical(expected[f]) != canonical(record[f]):
                problems.append("check: field '%s' differs from the expected record" % f)
    controls = []
    for i, ctl in enumerate(card["controls"]):
        c_code, c_seconds, c_raw, c_record, c_why = run_once(folder, argvs[i + 1], minutes)
        status = None if c_record is None else c_record.get("STATUS")
        found, observed = judge_control(ctl, c_code, c_record, c_why, expected, minutes)
        problems += ["control %d (%s): %s" % (i, ctl["description"], text) for text in found]
        controls.append({"description": ctl["description"], "exit": c_code, "seconds": c_seconds,
                         "record_status": status, "record_sha256": sha256(c_raw),
                         "differs_in_observed": observed})
    return {"STATUS": "FAIL" if problems else "PASS", "card_id": card["id"], "commit": commit,
            "python": platform.python_version(), "platform": platform.platform(),
            "script": check["script"], "script_sha256": sha256((folder / check["script"]).read_bytes()),
            "folder_sha256": folder_digest,
            "check": {"exit": code, "seconds": seconds, "record_sha256": sha256(raw),
                      "compared_fields": fields},
            "controls": controls, "problems": problems}


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("folder")
    ap.add_argument("--i-have-read-the-code", action="store_true", dest="read")
    ap.add_argument("--commit", default="COMMIT-NOT-RECORDED")
    ap.add_argument("--out", help="also write the record here; missing folders are created inside the repository only")
    args = ap.parse_args(argv)
    folder = pathlib.Path(args.folder)
    if not (folder / "card.json").is_file():
        print("no card.json in %s" % args.folder, file=sys.stderr)
        return 1
    if not args.read:
        print("Nothing was executed. With --i-have-read-the-code these files would be executed or importable:")
        for p in sorted(folder.rglob("*")):
            if p.is_file() and p.suffix in (".py", ".pyc", ".so", ".pyd", ".pth"):
                print("  %s  sha256 %s" % (p.relative_to(folder), sha256(p.read_bytes())))
        try:
            card = gate_validate.load_json(folder / "card.json")
            check = card.get("check") or {}
            entries = [check] + list(card.get("controls") or [])
            script = check.get("script")
            print("Commands, as they would be run:")
            for entry in entries:
                argv = argv_of(entry.get("command"), script)
                if argv:
                    print("  %s" % json.dumps(argv))
                else:
                    print("  refused, would not run: %s" % json.dumps(entry.get("command")))
            print("Dependencies: %s" % json.dumps(check.get("dependencies")))
        except (AttributeError, TypeError) + gate_validate.UNREADABLE as exc:
            print("card.json: unreadable (%s)" % type(exc).__name__)
        return 2
    out = pathlib.Path(args.out).resolve() if args.out else None
    if out and not out.parent.is_dir() and gate_validate.ROOT not in out.parents:  # before anything is run
        print("--out: the folder of %s does not exist; folders are created inside the repository only" % args.out,
              file=sys.stderr)
        return 1
    print(NETWORK_NOTE, file=sys.stderr)
    result = replay(folder, args.commit)
    text = json.dumps(result, indent=2) + "\n"
    sys.stdout.write(text)
    if out:
        try:
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_text(text, encoding="utf-8")
        except OSError as exc:
            print("--out: %s cannot be written (%s)" % (args.out, type(exc).__name__), file=sys.stderr)
            return 1
    return 0 if result["STATUS"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
