"""A temporary copy of the repository for tests that change records (standard library only).

Used by test_gate.py and test_site.py. The tree itself is never edited.
"""
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


class TreeCopy(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve() / "repo"
        shutil.copytree(ROOT, self.root,
                        ignore=shutil.ignore_patterns(".git", "site", "site-build-report", "__pycache__"))
        for name, text in (("records/decisions.jsonl", ""),):
            (self.root / name).write_text(text)  # the tests start from an empty decisions record
        self.assertEqual(self.run_tool("build_status.py").returncode, 0)

    def run_tool(self, name, *args):
        return subprocess.run([sys.executable, "-B", str(self.root / "tools" / name)] + [str(a) for a in args],
                              capture_output=True, text=True, cwd=str(self.root), timeout=300)

    def decide(self, card, status, *evidence, action="assign", reason="", revision=None):
        args = ["--card", card, "--status", status, "--action", action, "--reason", reason, "--by", "maintainer",
                "--date", "2026-12-31"]
        if revision is not None:
            args += ["--revision", revision]
        for pair in evidence:
            args += ["--evidence", pair]
        return self.run_tool("decide.py", *args)

    def write_line(self, **changes):
        """A line written past tools/decide.py, as a hand edit would do."""
        line = {"date": "2026-12-31", "card": "uts-proposition-14", "revision": 1, "action": "assign",
                "status": "disputed", "evidence": {}, "by": "maintainer"}
        line.update(changes)
        with open(self.root / "records/decisions.jsonl", "a", encoding="utf-8") as handle:
            handle.write(json.dumps(line) + "\n")

    def decisions(self):
        return (self.root / "records/decisions.jsonl").read_bytes()

    def edit_json(self, name, change):
        path = self.root / name
        data = json.loads(path.read_text(encoding="utf-8"))
        change(data)
        path.write_text(json.dumps(data, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")

    def replay_record(self, cid, folder):
        """Write a passing replay record of contributions/<folder> as it stands now, by hand: nothing of the
        contribution is executed, and the checksums are computed here independently of the tools."""
        base = self.root / "contributions" / folder
        card = json.loads((base / "card.json").read_text(encoding="utf-8"))
        digests = {p.relative_to(base).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in base.rglob("*") if p.is_file() and "__pycache__" not in p.parts}
        record = {"STATUS": "PASS", "card_id": cid, "commit": "a" * 40, "problems": [],
                  "script": card["check"]["script"], "script_sha256": digests[card["check"]["script"]],
                  "folder_sha256": hashlib.sha256(json.dumps(sorted(digests.items())).encode("utf-8")).hexdigest(),
                  "check": {"exit": 0, "seconds": 0, "record_sha256": "0" * 64, "compared_fields":
                            ["STATUS", "values"] + [f for f in card["check"].get("compare_fields", [])
                                                    if f not in ("STATUS", "values")]},
                  "controls": [{"record_status": "FAIL", "exit": c["exit"], "differs_in_observed": c["differs_in"]}
                               for c in card["controls"]]}
        path = self.root / "records" / "replays" / (cid + ".json")
        path.parent.mkdir(exist_ok=True)
        path.write_text(json.dumps(record), encoding="utf-8")
        return path.relative_to(self.root).as_posix()

    def status(self, card):
        return json.loads((self.root / "records/status.json").read_text(encoding="utf-8"))["cards"][card]

    def in_force(self, card):
        return [e["status"] for e in self.status(card)["status"]]

    def validate(self):
        r = self.run_tool("gate_validate.py")
        return r.returncode, json.loads(r.stdout)["errors"]

    def assert_valid(self):
        self.assertEqual(self.validate(), (0, []))

    def assert_rejected(self, needle):
        code, errors = self.validate()
        self.assertEqual(code, 1, errors)
        self.assertTrue(any(needle in e for e in errors), (needle, errors))
