#!/usr/bin/env python3
"""Tests of the admission gate. Set GATE_NO_EXEC=1 to skip the tests that execute an example's check script
(CI does so on pull requests, where the example folder is contributed code)."""
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

TOOLS = pathlib.Path(__file__).resolve().parent
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))
import atlas_slugs  # noqa: E402
import gate_replay  # noqa: E402
import gate_validate  # noqa: E402
import status_rules  # noqa: E402
from tree_copy import TreeCopy  # noqa: E402

GOOD = ROOT / "contributions" / "EXAMPLE-reconstruction"
BAD = ROOT / "contributions" / "EXAMPLE-rejected"
NO_EXEC = os.environ.get("GATE_NO_EXEC") == "1"


def tool(name, *args):
    return subprocess.run([sys.executable, "-B", str(TOOLS / name)] + [str(a) for a in args],
                          capture_output=True, text=True, cwd=ROOT, timeout=300)


class Validator(unittest.TestCase):
    def test_good_example_accepted(self):
        r = tool("gate_validate.py", GOOD)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertEqual(json.loads(r.stdout)["errors"], [])

    def test_bad_example_rejected_with_three_errors(self):
        r = tool("gate_validate.py", BAD)
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
        where = "contributions/EXAMPLE-rejected: "
        self.assertEqual(sorted(json.loads(r.stdout)["errors"]), sorted(where + e for e in (
            "controls: fewer than 1 item(s) (minItems)",
            "limits: placeholder text is not a statement of what is not checked",
            "sources[0]: a premise source needs a locator")))

    def card_errors(self, **changes):
        with tempfile.TemporaryDirectory() as tmp:
            folder = pathlib.Path(tmp) / "case"
            shutil.copytree(GOOD, folder)
            card = json.loads((folder / "card.json").read_text())
            card.update(changes)
            (folder / "card.json").write_text(json.dumps(card))
            return gate_validate.validate(ROOT, [folder])

    def test_rules(self):
        for changes, needle in (
                ({"falsifier": "TBD"}, "falsifier: placeholder"),
                ({"limits": "-"}, "limits: placeholder"),
                ({"hypotheses": []}, "hypotheses: fewer than 1"),
                ({"kind": "answer-to-open-question"}, "at least one open cell"),
                ({"targets": ["no-such-id"]}, "is not an existing"),
                ({"extra": 1}, "unknown field 'extra'"),
                ({"ai_use": {"used": True, "tools": [], "what_for": "x"}}, "verified_how"),
                ({"argument": "../x"}, "argument: file not found")):
            errors = self.card_errors(**changes)["errors"]
            self.assertTrue(any(needle in e for e in errors), (changes, errors))
        self.assertEqual(self.card_errors(kind="prior-work-pointer", hypotheses=[])["errors"], [])

    def test_contribution_may_carry_only_stated(self):
        words = [s["id"] for s in gate_validate.load_json(ROOT / "schema" / "status.json")["statuses"]]
        for log in ([], [{"status": "stated", "evidence": {}}]):
            self.assertEqual(self.card_errors(status=log)["errors"], [], log)
        evidence = {k: "x" for k in ("record_path", "commit", "reader", "date", "scope", "quote")}
        for word in [w for w in words if w != "stated"] + ["reviewed"]:
            errors = self.card_errors(status=[{"status": word, "evidence": evidence}])["errors"]
            self.assertTrue(any("cannot give itself '%s'" % word in e and "the maintainer" in e for e in errors),
                            (word, errors))
            self.assertTrue(any("is not one of ['stated']" in e for e in errors), (word, errors))

    def test_root_argument_and_wrong_folder(self):
        r = tool("gate_validate.py", ".")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIsNotNone(json.loads(r.stdout)["negative_example"])
        r = tool("gate_validate.py", "schema")
        self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
        self.assertIn("is not a contribution folder", r.stderr)

    def test_open_cell_addresses(self):
        nine = ["%s-%s" % (d, q) for d in ("event", "region", "transition")
                for q in ("determination", "visibility", "stable-recovery")]
        for target in nine:
            report = self.card_errors(kind="answer-to-open-question", targets=[target])
            self.assertEqual(report["errors"], [], target)
            self.assertFalse([w for w in report["warnings"] if "deprecated" in w], target)
        rows = gate_validate.load_json(ROOT / "records" / "open.json")["cells"]
        self.assertEqual(sorted(atlas_slugs.cell_address(r) for r in rows), sorted(nine))
        old = self.card_errors(kind="answer-to-open-question", targets=["event-exact-determination"])
        self.assertEqual(old["errors"], [])
        self.assertTrue(any("deprecated" in w and "event-determination" in w for w in old["warnings"]))
        bad = self.card_errors(targets=["event-stability"])["errors"]
        self.assertTrue(any("is not an existing" in e for e in bad), bad)

    def test_weak_words_are_warnings(self):
        report = self.card_errors(statement="Obviously p = 0.")
        self.assertEqual(report["errors"], [])
        self.assertTrue(any("obviously" in w for w in report["warnings"]))

    def test_duplicate_id(self):
        report = gate_validate.validate(ROOT, [GOOD, GOOD])
        self.assertTrue(any("is already used" in e for e in report["errors"]))

    def test_status_vocabulary(self):
        names = [s["id"] for s in gate_validate.load_json(ROOT / "schema" / "status.json")["statuses"]]
        self.assertEqual(len(names), len(set(names)))
        for word in ("reviewed", "verified", "accepted", "endorsed"):
            self.assertFalse([n for n in names if word in n.lower()])
        # A result card may carry any status; a contributed card only "stated".
        for schema, expected in (("result.schema.json", names), ("contribution.schema.json", ["stated"])):
            data = gate_validate.load_json(ROOT / "schema" / schema)
            self.assertEqual(data["properties"]["status"]["items"]["properties"]["status"]["enum"], expected)


class Replay(unittest.TestCase):
    def test_refuses_without_flag(self):
        r = tool("gate_replay.py", GOOD)
        self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
        self.assertIn("Nothing was executed", r.stdout)
        self.assertIn("check.py", r.stdout)

    @unittest.skipIf(NO_EXEC, "GATE_NO_EXEC=1")
    def test_good_example_replays_and_control_fails(self):
        r = tool("gate_replay.py", GOOD, "--i-have-read-the-code")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        record = json.loads(r.stdout)
        self.assertEqual(record["STATUS"], "PASS")
        self.assertEqual([c["record_status"] for c in record["controls"]], ["FAIL"])
        self.assertIn("Network isolation must come from the CI runner", r.stderr)

    def tampered(self, mutate):
        with tempfile.TemporaryDirectory() as tmp:
            folder = pathlib.Path(tmp) / "case"
            shutil.copytree(GOOD, folder)
            mutate(folder)
            return gate_replay.replay(folder)

    @unittest.skipIf(NO_EXEC, "GATE_NO_EXEC=1")
    def test_tampered_expected_record_fails(self):
        def mutate(folder):
            p = folder / "expected.json"
            data = json.loads(p.read_text())
            data["values"]["multiplicity_at_zero"] = 3
            p.write_text(json.dumps(data))
        result = self.tampered(mutate)
        self.assertEqual(result["STATUS"], "FAIL")
        self.assertIn("check: field 'values' differs from the expected record", result["problems"])

    @unittest.skipIf(NO_EXEC, "GATE_NO_EXEC=1")
    def test_control_that_passes_is_rejected(self):
        def mutate(folder):
            p = folder / "card.json"
            card = json.loads(p.read_text())
            card["controls"][0]["command"] = ["python3", "check.py"]
            p.write_text(json.dumps(card))
        result = self.tampered(mutate)
        self.assertEqual(result["STATUS"], "FAIL")
        self.assertTrue(any(x.startswith("control 0") for x in result["problems"]))


COMMIT = "a" * 40
SCRIPT = "central-wave-trace-rate"  # a deposited script with a shipped control
ISSUE = "https://example.org/issues/1"
CARD = "uts-proposition-14"


class Decisions(TreeCopy):
    """The decisions record and the generated status.json. Every test works on its own copy of the tree."""

    def test_disputed_survives_a_rebuild(self):
        r = self.decide(CARD, "disputed", "issue_id=" + ISSUE)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(json.loads(r.stdout)["card"], CARD)
        texts = []
        for _ in range(2):
            self.assertEqual(self.run_tool("build_status.py").returncode, 0)
            texts.append((self.root / "records/status.json").read_bytes())
            self.assertIn("disputed", self.in_force(CARD))
        self.assertEqual(texts[0], texts[1])
        self.assert_valid()
        r = self.decide(CARD, "disputed", action="lift", reason="Answered in the open.")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertNotIn("disputed", self.in_force(CARD))
        self.assertEqual([(e["state"], e["reason"]) for e in self.status(CARD)["history"]],
                         [("lifted", "Answered in the open.")])
        self.assert_valid()

    def test_hand_edit_of_status_json_fails(self):
        path = self.root / "records/status.json"
        data = json.loads(path.read_text())
        data["cards"][CARD]["status"].append({"status": "formally-checked", "evidence": {}})
        path.write_text(json.dumps(data, indent=1, sort_keys=True) + "\n")
        self.assert_rejected("records/status.json is a generated file and differs from what the decisions record")

    def test_missing_or_empty_evidence(self):
        before = self.decisions()
        for evidence in ({}, {"file": "README.md", "theorem": "", "premises_not_formalized": "two"}):
            pairs = ["%s=%s" % kv for kv in evidence.items()]
            r = self.decide(CARD, "formally-checked", *pairs)
            self.assertEqual(r.returncode, 1, r.stdout)
            self.assertIn("needs evidence field 'theorem'", r.stderr)
            self.assertEqual(self.decisions(), before)
            self.write_line(status="formally-checked", evidence=evidence)
            self.assert_rejected("decisions.jsonl line 1: 'formally-checked' needs evidence field 'theorem'")
            (self.root / "records/decisions.jsonl").write_text("")

    def test_evidence_that_is_not_text(self):
        for value in ([], {}, False, True, 0, 7, ["x"], None):
            self.write_line(status="read-by-human", evidence={"reader": value, "date": "2026-12-31", "scope": "the statement"})
            self.assert_rejected("decisions.jsonl line 1: 'read-by-human' needs evidence field 'reader'")
            (self.root / "records/decisions.jsonl").write_text("")
        r = self.decide(CARD, "read-by-human", "reader=A reader", "date=2026-12-31", "scope=the statement")
        self.assertEqual(r.returncode, 0, r.stderr)  # text is accepted
        self.assert_valid()

    def test_line_rules(self):
        good = {"status": "disputed", "evidence": {"issue_id": ISSUE}}
        for changes, needle in (
                (dict(good, card="uts-proposition-999"), "does not exist (a result card or an admitted"),
                (dict(good, revision=2), "revision 2 of 'uts-proposition-14' does not exist"),
                (dict(good, evidence={"issue_id": "12"}), "issue_id to be an https:// address"),
                (dict(good, action="lift", reason="r"), "lift: no earlier assignment"),
                (dict(good, action="lift"), "a non-empty reason is required"),
                (dict(good, status="stated"), "is not one of"),
                (dict(good, date="2026-02-30"), "date: not a date"),
                ({"status": "formally-checked", "evidence": {"file": "no/such.lean", "theorem": "t",
                                                             "premises_not_formalized": "two"}},
                 "evidence 'file' names no file in the repository")):
            self.write_line(**changes)
            self.assert_rejected(needle)
            (self.root / "records/decisions.jsonl").write_text("")

    def test_lines_not_in_force_are_still_checked_for_form(self):
        for status, evidence, needle in (
                ("disputed", {"issue_id": "12"}, "issue_id to be an https:// address"),
                ("replayed", {"record_path": "records/no-such.json", "commit": "12", "scope": "s"},
                 "commit must be 40 hexadecimal digits")):
            self.write_line(status=status, evidence=evidence)
            self.write_line(status=status, evidence={}, action="lift", reason="r")
            self.assert_rejected(needle)
            (self.root / "records/decisions.jsonl").write_text("")

    def test_unknown_card_is_named(self):
        r = self.decide("uts-proposition-999", "disputed", "issue_id=" + ISSUE)
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertIn("card 'uts-proposition-999' does not exist", r.stderr)

    def test_second_lift_is_rejected(self):
        self.assertEqual(self.decide(CARD, "disputed", "issue_id=" + ISSUE).returncode, 0)
        self.assertEqual(self.decide(CARD, "disputed", action="lift", reason="r").returncode, 0)
        r = self.decide(CARD, "disputed", action="lift", reason="r")
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertIn("not already lifted", r.stderr)

    def test_links_change_no_status(self):
        before = (self.root / "records/status.json").read_bytes()
        planted = {"card": CARD, "script": SCRIPT, "basis": "b", "supports": "s", "leaves_open": "l", "kind": "k"}
        for change in (lambda d: d["links"].append(planted), lambda d: d["links"].clear()):
            self.edit_json("records/links.json", change)
            r = self.run_tool("build_checks_index.py")
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertEqual(self.run_tool("build_status.py").returncode, 0)
            self.assertEqual((self.root / "records/status.json").read_bytes(), before)
            self.assert_valid()

    def test_link_rules(self):
        good = json.loads((self.root / "records/links.json").read_text(encoding="utf-8"))["links"]
        self.assertTrue(good)
        self.assert_valid()
        first = good[0]
        for extra, needle in (
                (dict(first, card="uts-proposition-999"), "'uts-proposition-999' is not an existing result card"),
                (dict(first, script="no-such-script"), "'no-such-script' is not the id of a script"),
                (dict(first), "is listed twice"),
                (dict(first, card=CARD, supports=" "), "supports: does not match pattern"),
                (dict(first, card=CARD, basis=""), "basis: does not match pattern"),
                (dict(first, card=CARD, kind=""), "kind: does not match pattern"),
                (dict(first, card=CARD), "its links differ from records/links.json")):
            (self.root / "records/links.json").write_text(json.dumps({"links": good + [extra]}))
            self.assert_rejected(needle)

    def test_the_index_refuses_an_unknown_link(self):
        before = (self.root / "records/checks.json").read_bytes()
        self.edit_json("records/links.json", lambda d: d["links"][0].update(script="no-such-script"))
        r = self.run_tool("build_checks_index.py")
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertIn("unknown result or script", r.stderr)
        self.assertEqual((self.root / "records/checks.json").read_bytes(), before)

    def test_status_written_into_a_result_card_is_refused(self):
        self.edit_json("records/results.json", lambda d: d["cards"][0].update(
            status=[{"status": "disputed", "evidence": {"issue_id": ISSUE}}]))
        self.assert_rejected("has no effect; record it with tools/decide.py")


class DepositedRuns(TreeCopy):
    """"replayed" from a run of a deposited script, read from the run files."""

    def evidence(self, run_changes=None, file_commit=COMMIT, **changes):
        index = json.loads((self.root / "records/checks.json").read_text())
        path = next(s["path"] for s in index["scripts"] if s["id"] == SCRIPT)
        run = {"script": "/".join(path.split("/")[-2:]), "exit": 0, "output_equal": "yes",
               "controls": [{"record_status": "FAIL"}]}
        run.update(run_changes or {})
        (self.root / "records/check-runs/test-run.json").write_text(
            json.dumps({"commit": file_commit, "runs": [run]}))
        out = {"record_path": "records/check-runs/test-run.json", "commit": COMMIT, "scope": "The rate.",
               "script": SCRIPT}
        out.update(changes)
        return ["%s=%s" % kv for kv in out.items()]

    def test_a_complete_run_is_accepted(self):
        r = self.decide(CARD, "replayed", *self.evidence())
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("replayed", self.in_force(CARD))
        self.assert_valid()

    def test_replayed_needs_control_evidence(self):
        unmet = "the run files do not show exit 0"
        for kwargs, needle in (
                ({"run_changes": {"controls": []}}, unmet),
                ({"run_changes": {"controls": [{"record_status": "PASS"}]}}, unmet),
                ({"run_changes": {"controls": [{"record_status": "FAIL"}, {}]}}, unmet),
                ({"run_changes": {"exit": 1}}, unmet),
                ({"run_changes": {"output_equal": "no"}}, unmet),
                ({"run_changes": {"script_sha256": "0" * 64}}, "is not the script that was run"),
                ({"file_commit": None}, "do not name the commit"),
                ({"commit": "b" * 40}, "do not name the commit"),
                ({"commit": ""}, "needs evidence field 'commit'"),
                ({"scope": ""}, "needs evidence field 'scope'"),
                ({"record_path": ""}, "needs evidence field 'record_path'"),
                ({"script": "no-such-script"}, "script must be the id of a script")):
            r = self.decide(CARD, "replayed", *self.evidence(**kwargs))
            self.assertEqual(r.returncode, 1, kwargs)
            self.assertIn(needle, r.stderr, kwargs)

    def test_the_present_run_files_name_no_commit(self):
        r = self.decide(CARD, "replayed", "record_path=records/check-runs/runs.json", "commit=" + COMMIT,
                        "scope=s", "script=" + SCRIPT)
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertIn("do not name the commit", r.stderr)


class GateRecords(TreeCopy):
    """"replayed" from a record of tools/gate_replay.py. The record is written by hand; nothing is executed."""

    CARD = "proposed-demo"

    def setUp(self):
        TreeCopy.setUp(self)
        self.folder = self.root / "contributions/demo"
        shutil.copytree(self.root / "contributions/EXAMPLE-reconstruction", self.folder)
        self.edit_json("contributions/demo/card.json", lambda d: d.update(id=self.CARD))
        r = self.run_tool("new_revision.py", self.CARD, "--reason", "admitted", "--date", "2026-12-31",
                          "--replay", self.replay_record(self.CARD, "demo"))
        self.assertEqual(r.returncode, 0, r.stderr)

    def folder_digest(self):
        """The folder hash, computed here independently of the tools."""
        pairs = sorted((p.relative_to(self.folder).as_posix(), hashlib.sha256(p.read_bytes()).hexdigest())
                       for p in self.folder.rglob("*") if p.is_file() and "__pycache__" not in p.parts)
        return hashlib.sha256(json.dumps(pairs).encode("utf-8")).hexdigest()

    CONTROL = {"record_status": "FAIL", "exit": 1,
               "differs_in_observed": ["multiplicity_at_infinity", "multiplicity_at_zero", "p"]}

    MAIN_RUN = {"exit": 0, "seconds": 0, "record_sha256": "0" * 64, "compared_fields": ["STATUS", "values"]}

    def record(self, **changes):
        record = {"problems": [], "folder_sha256": self.folder_digest(),
                  "STATUS": "PASS", "card_id": self.CARD, "commit": COMMIT, "script": "check.py",
                  "script_sha256": status_rules.file_sha256(self.folder / "check.py"),
                  "controls": [dict(self.CONTROL)], "check": dict(self.MAIN_RUN)}
        record.update(changes)
        (self.root / "records/replay-demo.json").write_text(json.dumps(record))

    def line(self, record_path="records/replay-demo.json"):
        self.write_line(card=self.CARD, status="replayed",
                        evidence={"record_path": record_path, "commit": COMMIT, "scope": "The roots."})

    def test_record_accepted_then_each_defect_rejected(self):
        self.record()
        self.line()
        self.assertEqual(self.run_tool("build_status.py").returncode, 0)
        self.assert_valid()
        for changes, needle in (({"STATUS": "FAIL"}, "STATUS is not PASS"),
                                ({"card_id": "other"}, "card_id is not"),
                                ({"commit": "b" * 40}, "commit differs"),
                                ({"controls": []}, "every record_status must be FAIL"),
                                ({"controls": [{"record_status": "PASS"}]}, "every record_status must be FAIL"),
                                ({"script_sha256": "0" * 64}, "script_sha256 differs"),
                                ({"script": "argument.txt"}, "not the check script of the card"),
                                ({"check": None}, "it has no object 'check' for the main run"),
                                ({"check": dict(self.MAIN_RUN, exit=2)}, "check.exit is not 0"),
                                ({"check": dict(self.MAIN_RUN, compared_fields=["STATUS"])},
                                 "check.compared_fields are not exactly the fields")):
            self.record(**changes)
            self.assert_rejected(needle)
        self.record()
        self.assert_valid()
        (self.folder / "check.py").write_text("print('changed')\n")
        self.assert_rejected("script_sha256 differs")

    def test_a_weak_record_is_rejected(self):
        self.record()
        self.line()
        self.assertEqual(self.run_tool("build_status.py").returncode, 0)
        self.assert_valid()
        good = self.CONTROL
        for changes, needle in (
                ({"problems": ["control 0: ended with exit code 2"]}, "list of problems is missing or not empty"),
                ({"controls": [good, good]}, "it has 2 control(s), the card has 1"),
                ({"controls": [dict(good, exit=2)]}, "did not end with the exit code of the card"),
                ({"controls": [dict(good, differs_in_observed=["p"])]}, "did not change every field"),
                ({"folder_sha256": "0" * 64}, "the folder changed since the replay; lift the status or record a new")):
            self.record(**changes)
            self.assert_rejected(needle)

    def test_a_failed_main_run_cannot_be_assigned_replayed(self):
        before = self.decisions()
        for changes, needle in (({"check": dict(self.MAIN_RUN, exit=2)}, "check.exit is not 0"),
                                ({"check": dict(self.MAIN_RUN, exit=False)}, "check.exit is not 0"),
                                ({"check": None}, "it has no object 'check'")):
            self.record(**changes)
            r = self.decide(self.CARD, "replayed", "record_path=records/replay-demo.json", "commit=" + COMMIT,
                            "scope=The roots.")
            self.assertEqual(r.returncode, 1, r.stdout)
            self.assertIn(needle, r.stderr)
            self.assertEqual(self.decisions(), before)

    def test_any_later_change_in_the_folder_ends_the_acceptance(self):
        self.record()
        self.line()
        self.assertEqual(self.run_tool("build_status.py").returncode, 0)
        (self.folder / "__pycache__").mkdir(exist_ok=True)
        (self.folder / "__pycache__/x.pyc").write_bytes(b"x")
        self.assert_valid()
        saved = {p: p.read_bytes() for p in self.folder.iterdir() if p.is_file()}

        def bogus_control():
            self.edit_json("contributions/demo/card.json",
                           lambda d: d["controls"][0].update(command=["python3", "check.py", "--bogus"]))

        def other_expected():
            self.edit_json("contributions/demo/expected.json", lambda d: d["values"].update(p="12345"))

        def helper():
            (self.folder / "impl.py").write_text("raise SystemExit(1)\n")

        for change in (bogus_control, other_expected, helper):
            change()
            self.assert_rejected("the folder changed since the replay")
            for path in self.folder.iterdir():
                if path.is_file() and path not in saved:
                    path.unlink()
            for path, data in saved.items():
                path.write_bytes(data)
            self.assert_valid()
        bogus_control()
        r = self.decide(self.CARD, "replayed", action="lift", reason="The folder changed.")
        self.assertEqual(r.returncode, 0, r.stderr)
        # lifting the status is not enough: the admitted folder itself is frozen until a new revision
        self.assert_rejected(status_rules.FROZEN)
        r = self.run_tool("new_revision.py", self.CARD, "--reason", "The control command changed.",
                          "--replay", self.replay_record(self.CARD, "demo"))
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assert_valid()

    @unittest.skipIf(NO_EXEC, "GATE_NO_EXEC=1")
    def test_a_record_of_the_replay_tool_holds_until_the_folder_changes(self):
        r = self.run_tool("gate_replay.py", "contributions/demo", "--i-have-read-the-code", "--commit", COMMIT,
                          "--out", "records/replay-demo.json")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertEqual(json.loads(r.stdout).get("folder_sha256"), self.folder_digest())
        r = self.decide(self.CARD, "replayed", "record_path=records/replay-demo.json", "commit=" + COMMIT,
                        "scope=The roots.")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assert_valid()
        (self.folder / "argument.txt").write_text("Another argument.\n")
        self.assert_rejected("the folder changed since the replay")

    def test_record_path_must_exist_inside_and_show_a_run(self):
        for path, needle in (("records/no-such.json", "not a file inside the repository"),
                             ("../outside.json", "not a file inside the repository"),
                             ("records/open.json", "does not show a run")):
            self.line(path)
            self.assert_rejected(needle)
            (self.root / "records/decisions.jsonl").write_text("")

    def test_changed_wording_of_an_admitted_contribution(self):
        self.edit_json("contributions/demo/card.json", lambda d: d["hypotheses"].append("One more."))
        self.assert_rejected("proposed-demo: statement changed without a new revision")
        r = self.run_tool("new_revision.py", "contributions/demo", "--reason", "A hypothesis was missing.",
                          "--replay", self.replay_record(self.CARD, "demo"))
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assert_valid()

    def test_an_admitted_card_cannot_disappear(self):
        self.edit_json("contributions/demo/card.json", lambda d: d.update(id="proposed-renamed"))
        self.assert_rejected("has an entry but there is no card with this id")
        shutil.rmtree(self.folder)
        self.assert_rejected("proposed-demo: has an entry but there is no card with this id")


class Revisions(TreeCopy):
    def reword(self):
        self.edit_json("records/results.json", lambda d: next(
            c for c in d["cards"] if c["id"] == CARD).update(statement_tex="A new wording."))

    def test_statement_change_needs_a_new_revision(self):
        self.assertEqual(self.decide(CARD, "disputed", "issue_id=" + ISSUE).returncode, 0)
        self.reword()
        self.assert_rejected("uts-proposition-14: statement changed without a new revision; run tools/new_revision.py")
        r = self.run_tool("new_revision.py", CARD, "--reason", "A misprint.")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("disputed stays in force (raised on revision 1)", r.stdout)
        self.assert_valid()
        self.assertEqual(self.status(CARD)["revision"], 2)
        self.assertIn("disputed", self.in_force(CARD))
        self.assertEqual(self.dispute(CARD)["raised_on_revision"], 1)
        self.assertEqual(self.status(CARD)["history"], [])
        r = self.run_tool("new_revision.py", CARD, "--reason", "Again.")
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertIn("is unchanged", r.stderr)

    def dispute(self, card):
        return next(e for e in self.status(card)["status"] if e["status"] == "disputed")

    def test_a_dispute_lasts_until_it_is_lifted(self):
        self.assertEqual(self.decide(CARD, "disputed", "issue_id=" + ISSUE).returncode, 0)
        self.assertNotIn("raised_on_revision", self.dispute(CARD))
        self.assertEqual(self.decide(CARD, "read-by-human", "reader=A", "date=2026-12-31", "scope=s").returncode, 0)
        for n in (2, 3):
            self.edit_json("records/results.json", lambda d: next(
                c for c in d["cards"] if c["id"] == CARD).update(statement_tex="Wording %d." % n))
            r = self.run_tool("new_revision.py", CARD, "--reason", "Changed.")
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertIn("disputed stays in force (raised on revision 1)", r.stdout)
            self.assertEqual(self.dispute(CARD)["raised_on_revision"], 1)
            self.assertNotIn("read-by-human", self.in_force(CARD))
        self.assert_valid()
        r = self.decide(CARD, "disputed", action="lift", reason="Answered.")
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertIn("lifted with --revision 1", r.stderr)
        r = self.decide(CARD, "disputed", action="lift", revision=1)
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertIn("a non-empty reason is required", r.stderr)
        r = self.decide(CARD, "disputed", action="lift", reason="Answered.", revision=1)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assert_valid()
        self.assertNotIn("disputed", self.in_force(CARD))
        self.assertEqual(sorted((e["status"], e["state"], e["revision"]) for e in self.status(CARD)["history"]),
                         [("disputed", "lifted", 1), ("read-by-human", "earlier-revision", 1)])

    def test_stored_wording_cannot_be_rewritten(self):
        self.edit_json("records/revisions.json",
                       lambda d: d["cards"][CARD][0]["content"].update(statement_tex="Rewritten."))
        self.assert_rejected("stored wording of revision 1 does not match its sha256")

    def test_every_result_has_an_entry(self):
        self.edit_json("records/revisions.json", lambda d: d["cards"].pop(CARD))
        self.assert_rejected("result card has no entry")

    def test_examples_are_never_admitted(self):
        before = (self.root / "records/revisions.json").read_bytes()
        for name in ("proposed-example-reconstruction", "contributions/EXAMPLE-reconstruction"):
            r = self.run_tool("new_revision.py", name, "--reason", "r")
            self.assertEqual(r.returncode, 1, r.stdout)
            self.assertIn("can never be admitted", r.stderr)
        self.assertEqual((self.root / "records/revisions.json").read_bytes(), before)


class CardCase(unittest.TestCase):
    """A temporary copy of the good example, outside the repository."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = pathlib.Path(tmp.name).resolve() / "case"
        shutil.copytree(GOOD, self.folder, ignore=shutil.ignore_patterns("__pycache__"))

    def edit(self, change, name="card.json"):
        path = self.folder / name
        data = json.loads(path.read_text(encoding="utf-8"))
        change(data)
        path.write_text(json.dumps(data), encoding="utf-8")

    def errors(self):
        return gate_validate.validate(ROOT, [self.folder])["errors"]

    def assert_error(self, needle):
        errors = self.errors()
        self.assertTrue(any(needle in e for e in errors), (needle, errors))

    def unchecked_replay(self):
        """replay() with the validator silenced, to test the replay tool's own guards."""
        with mock.patch.object(gate_validate, "validate", return_value={"errors": []}):
            return gate_replay.replay(self.folder)


class ScriptNames(CardCase):
    NAME = "-cimport sys#.py"

    def use_script(self, name):
        shutil.copy(self.folder / "check.py", self.folder / name)

        def change(card):
            card["check"].update(script=name, command=["python3", name])
            card["controls"][0]["command"][1] = name
        self.edit(change)

    def test_a_name_that_reads_as_an_option_is_refused(self):
        self.use_script(self.NAME)
        self.assert_error("check.script: must be a plain file name inside the folder")
        self.assert_error("never an option such as -c or -m")

    def test_other_names_and_commands(self):
        (self.folder / "-x.txt").write_text("x")
        (self.folder / "sub").mkdir()
        (self.folder / "sub/data.json").write_text("{}")
        shutil.copy(self.folder / "expected.json", self.folder / ".expected.json")
        self.edit(lambda c: (c.update(argument="-x.txt"), c["check"].update(expected_record=".expected.json"),
                             c["check"]["command"].extend(["sub/data.json"]),
                             c["controls"][0]["command"].__setitem__(0, "python")))
        for needle in ("argument: must be a plain file name", "check.expected_record: must be a plain file name",
                       "check.command: the file argument 'sub/data.json'", 'controls[0].command: must be ["python3"'):
            self.assert_error(needle)

    def test_the_replay_refuses_another_second_element(self):
        self.edit(lambda c: c["controls"][0].update(command=["python3", "-cprint(1)"]))
        with mock.patch.object(gate_replay.subprocess, "Popen", side_effect=AssertionError("something was run")):
            result = self.unchecked_replay()
        self.assertEqual(result["STATUS"], "FAIL")
        self.assertIn("refused: nothing was run", result["problems"][0])
        r = tool("gate_replay.py", self.folder)
        self.assertIn('refused, would not run: ["python3", "-cprint(1)"]', r.stdout)

    def test_the_listing_shows_what_would_run(self):
        r = tool("gate_replay.py", self.folder)
        self.assertIn(json.dumps([sys.executable, "-B", "-s", "./check.py", "--mutate", "p=1/100"]), r.stdout)

    @unittest.skipIf(NO_EXEC, "GATE_NO_EXEC=1")
    def test_the_file_is_run_not_its_name(self):
        name = "-cimport sys;sys.exit(0)#.py"
        self.use_script(name)
        (self.folder / name).write_text("raise SystemExit(7)\n")
        self.assertIn("check: exit 7", self.unchecked_replay()["problems"])


class MalformedCards(CardCase):
    def report(self, *args):
        r = tool("gate_validate.py", *args)
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
        self.assertNotIn("Traceback", r.stderr)
        return json.loads(r.stdout)["errors"]

    def test_wrong_types_are_reported(self):
        original = (self.folder / "card.json").read_bytes()
        for field in ("sources", "controls", "targets"):
            self.edit(lambda c: c.update({field: 5}))
            errors = self.report(self.folder)
            self.assertIn("contributions/case: %s: expected type array" % field, errors)
            (self.folder / "card.json").write_bytes(original)

    def test_over_long_name_and_deep_nesting(self):
        self.edit(lambda c: c.update(argument="a" * 300))
        errors = self.report(self.folder)
        self.assertTrue(any("argument:" in e for e in errors), errors)
        (self.folder / "card.json").write_text("[" * 200000)
        self.assertEqual(self.report(self.folder), ["contributions/case: card.json unreadable (RecursionError)"])

    def test_deep_expected_record(self):
        (self.folder / "expected.json").write_text("[" * 200000)
        self.assertEqual(self.report(self.folder),
                         ["contributions/case: check.expected_record: unreadable (RecursionError)"])

    def test_text_that_is_no_utf8(self):
        self.edit(lambda c: c.update(title="x\ud800"))
        self.assertEqual(self.report(self.folder),
                         ["contributions/case: card.json unreadable (UnicodeEncodeError)"])

    def test_an_id_with_a_line_break(self):
        self.edit(lambda c: c.update(id=c["id"] + "\n"))
        self.assert_error("id: does not match pattern")
        self.assertEqual(gate_validate.check_schema("a\n", {"type": "string", "pattern": "^a$"}),
                         ["card: does not match pattern ^a$"])


class StrictOutput(CardCase):
    """A run whose output has two readings, or is not JSON, does not replay."""

    PASS = ('{"STATUS": "PASS", "values": {"p": "0", "multiplicity_at_zero": 2, "multiplicity_at_infinity": 2}}')
    FAIL = ('{"STATUS": "FAIL", "values": {"p": "1/100", "multiplicity_at_zero": 0, '
            '"multiplicity_at_infinity": 0}}')

    def run_with(self, main=None, control=None):
        """replay() of the example with a check.py that prints these texts."""
        (self.folder / "check.py").write_text(
            "import sys\nmutated = len(sys.argv) > 1\nprint(%r if mutated else %r)\n"
            "raise SystemExit(1 if mutated else 0)\n" % (control or self.FAIL, main or self.PASS), encoding="utf-8")
        return gate_replay.replay(self.folder)

    @staticmethod
    def extended(text, more):
        return text[:-1] + ", " + more + "}"

    @unittest.skipIf(NO_EXEC, "GATE_NO_EXEC=1")
    def test_the_main_run_and_a_control_are_read_strictly(self):
        self.assertEqual(self.run_with()["STATUS"], "PASS")
        for more, reason in (('"STATUS": "PASS"', "duplicate key"), ('"n": {"a": 1, "a": 2}', "duplicate key"),
                             ('"n": NaN', "NaN is not a JSON value"), ('"n": Infinity', "Infinity is not"),
                             ('"n": [-Infinity]', "-Infinity is not"), ('"n": 1e999', "too large to be finite")):
            for which, prefix in (("main", "check: "), ("control", "control 0 (")):
                text = self.extended(self.PASS if which == "main" else self.FAIL, more)
                result = self.run_with(**{which: text})
                self.assertEqual(result["STATUS"], "FAIL", (which, more))
                self.assertTrue(any(x.startswith(prefix) and "stdout is not one JSON object (" in x and reason in x
                                    for x in result["problems"]), (which, more, result["problems"]))
        # the last of two STATUS words would win in a lenient reader
        result = self.run_with(main='{"STATUS": "FAIL", ' + self.PASS[1:])
        self.assertEqual(result["STATUS"], "FAIL")

    def test_the_validator_reads_the_expected_record_strictly(self):
        good = (self.folder / "expected.json").read_text(encoding="utf-8").rstrip()
        for more in ('"n": NaN', '"n": -Infinity', '"n": 1e999'):
            (self.folder / "expected.json").write_text(self.extended(good, more), encoding="utf-8")
            self.assert_error("check.expected_record: unreadable (ValueError)")


class ArgumentFile(CardCase):
    def test_the_argument_must_be_written_out(self):
        self.assertEqual(self.errors(), [])
        for data, needle in ((b"", "argument: argument.txt holds no text"),
                             (b" \n\t\n", "argument: argument.txt holds no text"),
                             (b"\xef\xbb\xbf\n", "argument: argument.txt holds no text"),
                             (b"\xff\xfe x", "argument: argument.txt is not UTF-8 text")):
            (self.folder / "argument.txt").write_bytes(data)
            self.assert_error(needle)


class ExpectedValues(CardCase):
    def test_compare_fields_must_name_values(self):
        self.edit(lambda c: c["check"].update(compare_fields=["STATUS"]))
        self.assert_error('check.compare_fields: must include "values"')

    def test_expected_record_needs_values(self):
        (self.folder / "expected.json").write_text('{"STATUS": "PASS"}')
        self.assert_error("check.expected_record: needs an object 'values'")

    def test_differs_in_names_a_value(self):
        self.edit(lambda c: c["controls"][0].update(differs_in=["nosuch"]))
        self.assert_error("controls[0].differs_in: 'nosuch' is not a field of the expected record's values")

    def test_differs_in_does_not_name_a_top_level_key(self):
        # the replay looks the names up in values only, so a top-level key of the expected record is refused
        self.edit(lambda c: c["controls"][0].update(differs_in=["STATUS"]))
        self.assert_error("controls[0].differs_in: 'STATUS' is not a field of the expected record's values")

    @unittest.skipIf(NO_EXEC, "GATE_NO_EXEC=1")
    def test_the_replay_always_compares_values(self):
        self.edit(lambda c: c["check"].update(compare_fields=["STATUS"]))
        self.edit(lambda d: d["values"].update(p="999"), "expected.json")
        self.assertIn("check: field 'values' differs from the expected record", self.unchecked_replay()["problems"])


class FolderName(CardCase):
    RULE = ("folder: the folder name must consist of letters, digits, hyphens and underscores and start with a "
            "letter or digit")

    def test_the_name_rule_of_the_replay_workflow(self):
        workflow = (ROOT / ".github" / "workflows" / "gate.yml").read_text(encoding="utf-8")
        self.assertIn("=~ ^%s$ ]]" % gate_validate.FOLDER_NAME.pattern, workflow)
        for name in ("_case", "-case", "ca.se", "ca se", "case\u00e9", "case\n"):
            self.folder = self.folder.rename(self.folder.parent / name)
            self.assertEqual(self.errors(), ["contributions/%s: %s" % (name, self.RULE)], repr(name))
        for name in ("A1_b-c", "9"):
            self.folder = self.folder.rename(self.folder.parent / name)
            self.assertEqual(self.errors(), [], name)


class ContributionFolders(TreeCopy):
    CID = "proposed-demo"

    def setUp(self):
        TreeCopy.setUp(self)
        self.folder = self.root / "contributions/demo"
        shutil.copytree(self.root / "contributions/EXAMPLE-reconstruction", self.folder)

    def rename(self):
        self.edit_json("contributions/demo/card.json", lambda d: d.update(id=self.CID))

    def single(self):
        r = self.run_tool("gate_validate.py", "contributions/demo")
        return r.returncode, json.loads(r.stdout)["errors"]

    def test_one_folder_reports_a_used_id(self):
        code, errors = self.single()
        self.assertEqual(code, 1, errors)
        self.assertEqual(errors, ["contributions/demo: id 'proposed-example-reconstruction' is already used by "
                                  "contributions/EXAMPLE-reconstruction"])
        self.rename()
        self.assertEqual(self.single(), (0, []))

    def test_a_linked_folder_is_refused(self):
        self.rename()
        elsewhere = self.root / "elsewhere"
        self.folder.rename(elsewhere)
        self.folder.symlink_to(elsewhere, target_is_directory=True)
        needle = "contributions/demo: folder: symbolic links are not allowed"
        self.assert_rejected(needle)
        self.assertEqual(self.single(), (1, [needle]))
        before = (self.root / "records/revisions.json").read_bytes()
        for name in (self.CID, "contributions/demo"):
            r = self.run_tool("new_revision.py", name, "--reason", "admitted")
            self.assertEqual(r.returncode, 1, r.stdout)
            self.assertIn("symbolic link", r.stderr)
        self.assertEqual((self.root / "records/revisions.json").read_bytes(), before)

    def test_one_bad_card_does_not_hide_the_others(self):
        self.rename()
        self.edit_json("contributions/demo/card.json", lambda d: d.update(limits="-"))
        other = self.root / "contributions/deep"
        other.mkdir()
        (other / "card.json").write_text("[" * 200000)
        code, errors = self.validate()
        self.assertEqual(code, 1, errors)
        self.assertIn("contributions/deep: card.json unreadable (RecursionError)", errors)
        self.assertTrue(any(e.startswith("contributions/demo: limits") for e in errors), errors)

    def test_new_revision_does_not_crash_on_a_lone_surrogate(self):
        self.rename()
        path = self.folder / "card.json"
        card = json.loads(path.read_text(encoding="utf-8"))
        path.write_text(json.dumps(dict(card, title="x\ud800")), encoding="utf-8")
        r = self.run_tool("new_revision.py", self.CID, "--reason", "admitted")
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertNotIn("Traceback", r.stderr)
        self.assertIn("cannot be encoded as UTF-8", r.stderr)


class Admission(TreeCopy):
    """Admission takes a passing replay record of the contribution's check, and the validator keeps asking."""

    CID = "proposed-demo"

    def setUp(self):
        TreeCopy.setUp(self)
        self.folder = self.root / "contributions/demo"
        shutil.copytree(self.root / "contributions/EXAMPLE-reconstruction", self.folder)
        self.edit_json("contributions/demo/card.json", lambda d: d.update(id=self.CID))

    def admit(self, *extra):
        return self.run_tool("new_revision.py", self.CID, "--reason", "admitted", "--date", "2026-12-31", *extra)

    def replayed(self):
        """The record that tools/gate_replay.py itself writes for the folder as it is (this executes the check).
        records/replays/ is not made here: --out makes it."""
        path = "records/replays/%s.json" % self.CID
        r = self.run_tool("gate_replay.py", "contributions/demo", "--i-have-read-the-code", "--commit", COMMIT,
                          "--out", path)
        return path, r

    def refused(self, needle, *extra):
        before = (self.root / "records/revisions.json").read_bytes()
        r = self.admit(*extra)
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
        self.assertIn(needle, r.stderr)
        self.assertNotIn("Traceback", r.stderr)
        self.assertEqual((self.root / "records/revisions.json").read_bytes(), before)

    def entries(self):
        return json.loads((self.root / "records/revisions.json").read_text(encoding="utf-8"))["cards"][self.CID]

    @unittest.skipIf(NO_EXEC, "GATE_NO_EXEC=1")
    def test_a_passing_replay_admits(self):
        path, r = self.replayed()
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        r = self.admit("--replay", path)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assert_valid()
        record = json.loads((self.root / path).read_text())
        self.assertEqual(self.entries()[0]["admitted_on"], {
            "record_path": path, "commit": COMMIT, "script_sha256": record["script_sha256"],
            "folder_sha256": record["folder_sha256"]})

    @unittest.skipIf(NO_EXEC, "GATE_NO_EXEC=1")
    def test_a_wrong_expected_value_is_not_admitted(self):
        self.edit_json("contributions/demo/expected.json",
                       lambda d: d["values"].update(multiplicity_at_zero=3))
        path, r = self.replayed()
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
        self.assertEqual(json.loads((self.root / path).read_text())["STATUS"], "FAIL")
        self.refused("replay record: STATUS is not PASS", "--replay", path)
        self.refused("admission of proposed-demo needs --replay RECORD")
        self.assert_valid()

    def test_no_record_no_admission(self):
        self.refused("admission of proposed-demo needs --replay RECORD")
        self.refused("not a file inside the repository", "--replay", "records/no-such.json")
        outside = self.root.parent / "outside.json"
        outside.write_text((self.root / self.replay_record(self.CID, "demo")).read_text())
        self.refused("not a file inside the repository", "--replay", outside)
        (self.root / "records/broken.json").write_text("{")
        self.refused("does not parse as JSON", "--replay", "records/broken.json")
        (self.root / "records/list.json").write_text("[]")
        self.refused("is not a JSON object", "--replay", "records/list.json")
        self.assert_valid()

    def test_each_defect_of_a_record_refuses_admission(self):
        self.edit_json("contributions/demo/card.json", lambda d: d.update(id="proposed-other"))
        other = self.replay_record("proposed-other", "demo")  # passing, but of another card id
        self.edit_json("contributions/demo/card.json", lambda d: d.update(id=self.CID))
        self.refused("replay record: card_id is not proposed-demo", "--replay", other)
        path = self.replay_record(self.CID, "demo")
        good = json.loads((self.root / path).read_text())
        control = good["controls"][0]
        for changes, needle in (
                ({"STATUS": "FAIL"}, "STATUS is not PASS"),
                ({"commit": "COMMIT-NOT-RECORDED"}, "commit is not 40 hexadecimal digits"),
                ({"problems": ["x"]}, "list of problems is missing or not empty"),
                ({"controls": []}, "every record_status must be FAIL"),
                ({"controls": [control, control]}, "it has 2 control(s), the card has 1"),
                ({"controls": [dict(control, record_status="PASS")]}, "every record_status must be FAIL"),
                ({"controls": [dict(control, exit=2)]}, "did not end with the exit code of the card"),
                ({"controls": [dict(control, differs_in_observed=["p"])]}, "did not change every field"),
                ({"script_sha256": "0" * 64}, "script_sha256 differs from the script in the tree"),
                ({"folder_sha256": "0" * 64}, "folder_sha256 differs")):
            (self.root / path).write_text(json.dumps(dict(good, **changes)))
            self.refused(needle, "--replay", path)
        (self.root / path).write_text(json.dumps(good))
        self.assertEqual(self.admit("--replay", path).returncode, 0)  # the unchanged record is accepted
        self.assert_valid()

    def test_the_validator_keeps_checking_the_admission(self):
        path = self.replay_record(self.CID, "demo")
        self.assertEqual(self.admit("--replay", path).returncode, 0)
        self.assert_valid()
        saved = {p: (self.root / p).read_bytes() for p in ("records/revisions.json", path)}

        def block(**changes):
            self.edit_json("records/revisions.json",
                           lambda d: d["cards"][self.CID][0]["admitted_on"].update(changes))

        for change, needle in (
                (lambda: self.edit_json("records/revisions.json",
                                        lambda d: d["cards"][self.CID][0].pop("admitted_on")),
                 "proposed-demo: revision 1 has no admitted_on"),
                (lambda: (self.root / path).unlink(), "%s: replay record: not a file inside" % path),
                (lambda: self.edit_json(path, lambda d: d.update(STATUS="FAIL")),
                 "%s: replay record: STATUS is not PASS" % path),
                (lambda: block(commit="b" * 40), "commit differs"),
                (lambda: block(script_sha256="0" * 64), "script_sha256 differs from the one stored"),
                (lambda: block(folder_sha256=None), "folder_sha256 differs from the one stored")):
            change()
            self.assert_rejected(needle)
            for name, data in saved.items():
                (self.root / name).write_bytes(data)
            self.assert_valid()
        r = self.run_tool("gate_validate.py", "contributions/demo")
        self.assertEqual(r.returncode, 0, r.stdout)
        (self.root / path).unlink()
        r = self.run_tool("gate_validate.py", "contributions/demo")  # one folder alone is held to it too
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertIn(path, r.stdout)

    def test_every_revision_of_a_contribution_takes_a_record(self):
        path = self.replay_record(self.CID, "demo")
        self.assertEqual(self.admit("--replay", path).returncode, 0)
        self.refused("is unchanged since revision 1, and so is the folder", "--replay", path)
        self.edit_json("contributions/demo/card.json", lambda d: d["hypotheses"].append("One more."))
        self.refused("revision 2 of proposed-demo needs --replay RECORD")
        self.refused("folder_sha256 differs", "--replay", path)  # the record of the folder before the change
        self.assertEqual(self.admit("--replay", self.replay_record(self.CID, "demo")).returncode, 0)
        self.assert_valid()
        first, second = self.entries()
        self.assertEqual(("admitted_on" in first, "replayed_on" in first), (True, False))
        self.assertEqual(("admitted_on" in second, sorted(second["replayed_on"])),
                         (False, ["commit", "folder_sha256", "record_path", "script_sha256"]))
        self.edit_json("records/revisions.json", lambda d: d["cards"][self.CID][1].pop("replayed_on"))
        self.assert_rejected("proposed-demo: revision 2 has no replayed_on")
        self.edit_json("records/results.json", lambda d: next(
            c for c in d["cards"] if c["id"] == CARD).update(statement_tex="A new wording."))
        r = self.run_tool("new_revision.py", CARD, "--reason", "r", "--replay", path)
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertIn("a result card takes none", r.stderr)

    def test_the_admitted_folder_is_frozen(self):
        self.assertEqual(self.admit("--replay", self.replay_record(self.CID, "demo")).returncode, 0)
        self.assert_valid()
        number = 1

        def expected():
            self.edit_json("contributions/demo/expected.json", lambda d: d["values"].update(p="12345"))

        def script():
            with open(self.folder / "check.py", "a", encoding="utf-8") as handle:
                handle.write("# later\n")

        def controls():  # no pinned field changes, so the wording is the same
            self.edit_json("contributions/demo/card.json",
                           lambda d: d["controls"].append(dict(d["controls"][0], description="Again.")))

        for change in (expected, script, controls):
            change()
            self.assert_rejected(status_rules.FROZEN + " (revision %d)" % number)
            self.assert_rejected("record a new revision with a fresh passing replay")
            r = self.run_tool("gate_validate.py", "contributions/demo")  # one folder alone too
            self.assertIn(status_rules.FROZEN, r.stdout)
            self.assertEqual(r.returncode, 1)
            r = self.run_tool("gate_validate.py", "--before-replay", "contributions/demo")  # the step before a replay
            self.assertEqual(r.returncode, 0, r.stdout)
            self.assertNotIn(status_rules.FROZEN, r.stdout)
            r = self.admit("--replay", self.replay_record(self.CID, "demo"))
            self.assertEqual(r.returncode, 0, r.stderr)
            number += 1
            self.assert_valid()

    def test_a_lost_record_is_repaired_by_a_new_revision(self):
        path = self.replay_record(self.CID, "demo")
        self.assertEqual(self.admit("--replay", path).returncode, 0)
        (self.root / path).unlink()
        self.assert_rejected("not a file inside the repository")
        again = "records/replays/again.json"  # another name: the same bytes under the old one would restore it
        (self.root / self.replay_record(self.CID, "demo")).rename(self.root / again)
        r = self.admit("--replay", again)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assert_valid()

    @unittest.skipIf(NO_EXEC, "GATE_NO_EXEC=1")
    def test_a_changed_folder_is_replayed_and_recorded_with_the_tools(self):
        path, r = self.replayed()
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertEqual(self.admit("--replay", path).returncode, 0)
        with open(self.folder / "check.py", "a", encoding="utf-8") as handle:
            handle.write("# later\n")
        self.assert_rejected(status_rules.FROZEN)
        path, r = self.replayed()  # the frozen-folder error must not stop the replay that repairs it
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        r = self.admit("--replay", path)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assert_valid()

    def test_the_main_run_of_the_record_must_have_passed(self):
        path = self.replay_record(self.CID, "demo")
        good = json.loads((self.root / path).read_text())
        run = good["check"]

        def defects():
            for value in (2, False, "0", None):
                yield {"check": dict(run, exit=value)}, "check.exit is not 0"
            yield {"check": None}, "it has no object 'check'"
            for fields in (["STATUS"], ["STATUS", "values", "extra"], None):
                yield {"check": dict(run, compared_fields=fields)}, "check.compared_fields are not exactly"
            for value in ("0" * 63, "A" * 64, 0, None):
                yield {"check": dict(run, record_sha256=value)}, "check.record_sha256 is not 64"
                yield {"script_sha256": value}, "script_sha256 is not 64"
                yield {"folder_sha256": value}, "folder_sha256 is not 64"

        for changes, needle in defects():
            (self.root / path).write_text(json.dumps(dict(good, **changes)))
            self.refused(needle, "--replay", path)
        (self.root / path).write_text(json.dumps(good))
        self.assertEqual(self.admit("--replay", path).returncode, 0)
        self.assert_valid()
        for changes, needle in defects():  # the same on every later validation of the admission
            (self.root / path).write_text(json.dumps(dict(good, **changes)))
            self.assert_rejected(needle)


class ReplayOutput(TreeCopy):
    """gate_replay.py --out. The folder is made here and holds an empty card and no script, so that nothing can be
    executed, whatever the contributions of the tree hold: this test also runs with GATE_NO_EXEC=1."""

    def setUp(self):
        TreeCopy.setUp(self)
        (self.root / "contributions/out-demo").mkdir()
        (self.root / "contributions/out-demo/card.json").write_text("{}", encoding="utf-8")

    def out(self, target):
        return self.run_tool("gate_replay.py", "contributions/out-demo", "--i-have-read-the-code", "--out", target)

    def test_missing_folders_are_made_inside_the_repository_only(self):
        r = self.out("records/new/deeper/record.json")
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
        self.assertNotIn("Traceback", r.stderr)
        written = json.loads((self.root / "records/new/deeper/record.json").read_text(encoding="utf-8"))
        self.assertEqual(written["STATUS"], "FAIL")
        outside = self.root.parent / "nowhere"
        for target in (outside / "record.json", "../nowhere/record.json"):
            r = self.out(target)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertNotIn("Traceback", r.stderr)
            self.assertIn("folders are created inside the repository only", r.stderr)
            self.assertFalse(outside.exists())


class PinnedMacros(TreeCopy):
    def test_a_changed_macro_body_is_named(self):
        cards = gate_validate.load_json(self.root / "records/results.json")["cards"]
        card = next(c for c in cards if c["paper"] == "uts" and "\\dd" in c.get("macros_used", []))

        def body(name, text):
            self.edit_json("records/macros.json", lambda d: next(
                m for m in d["macros"] if m["paper"] == "uts" and m["name"] == name).update(body=text))

        body("\\headrulewidth", "1pt")  # no statement uses it
        self.assert_valid()
        body("\\dd", "\\mathrm{NOT\\,}d")
        self.assert_rejected("%s: statement changed without a new revision" % card["id"])
        self.assert_rejected("changed macro \\dd")
        r = self.run_tool("new_revision.py", card["id"], "--reason", "The symbol changed.")
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_the_pin_holds_exactly_the_macros_used(self):
        cards = gate_validate.load_json(ROOT / "records/results.json")["cards"]
        pinned = gate_validate.load_json(ROOT / "records/revisions.json")["cards"]
        for card in cards:
            content = pinned[card["id"]][-1]["content"]
            self.assertEqual(sorted(content["macros"]), sorted(card.get("macros_used", [])), card["id"])


class AmbiguousLift(TreeCopy):
    OTHER = "https://example.org/issues/2"

    def two_disputes(self):
        for issue in (ISSUE, self.OTHER):
            r = self.decide(CARD, "disputed", "issue_id=" + issue)
            self.assertEqual(r.returncode, 0, r.stderr)

    def test_a_lift_that_matches_two_is_refused(self):
        self.two_disputes()
        before = self.decisions()
        r = self.decide(CARD, "disputed", action="lift", reason="Answered.")
        self.assertEqual(r.returncode, 1, r.stdout)
        for part in ("2 assignments", ISSUE, self.OTHER):
            self.assertIn(part, r.stderr)
        self.assertEqual(self.decisions(), before)
        self.write_line(action="lift", reason="Answered.")
        self.assert_rejected("2 assignments of 'disputed'")
        self.assert_rejected(self.OTHER)

    def test_naming_one_lifts_it(self):
        self.two_disputes()
        r = self.decide(CARD, "disputed", "issue_id=" + self.OTHER, action="lift", reason="Answered.")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assert_valid()
        self.assertEqual([e["evidence"]["issue_id"] for e in self.status(CARD)["status"]
                          if e["status"] == "disputed"], [ISSUE])

    def test_the_same_assignment_cannot_stand_twice(self):
        self.assertEqual(self.decide(CARD, "disputed", "issue_id=" + ISSUE).returncode, 0)
        r = self.decide(CARD, "disputed", "issue_id=" + ISSUE)
        self.assertEqual(r.returncode, 1, r.stdout)
        self.assertIn("already stands on line 1", r.stderr)


class PapersFolder(unittest.TestCase):
    """papers/ holds byte copies of the files deposited on Zenodo: the list of checksums holds exactly these files,
    and each file has the size and md5 that its Zenodo record shows."""

    DEPOSITED = {"tidal-sky/The-Unrestricted-Tidal-Sky.pdf": ("79edc3fa8f4d500398f0c89ad5a9714c", 1087009),
                 "letter/Scalar-potential-obstructions.pdf": ("05eebae5a03227d6d2715ed21d55f079", 140552),
                 "letter/Supplemental-Material.pdf": ("c3f098b982166b73362b0a7bb49554fa", 203431),
                 "letter/reproducibility-pack.zip": ("e6b80c3e083791a2b73796375ba70ccf", 844090)}

    def test_the_files_are_the_deposited_ones(self):
        folder = ROOT / "papers"
        listed = dict(reversed(line.split("  ", 1)) for line in
                      (folder / "SHA256SUMS").read_text(encoding="utf-8").splitlines())
        self.assertEqual(sorted(listed), sorted(self.DEPOSITED))
        found = sorted(p.relative_to(folder).as_posix() for p in folder.rglob("*")
                       if p.is_file() and p.name not in ("README.md", "SHA256SUMS"))
        self.assertEqual(found, sorted(self.DEPOSITED))
        for name, (md5, size) in self.DEPOSITED.items():
            data = (folder / name).read_bytes()
            self.assertEqual(len(data), size, name)
            self.assertEqual(hashlib.md5(data).hexdigest(), md5, name)
            self.assertEqual(hashlib.sha256(data).hexdigest(), listed[name], name)


class ResultsIndex(TreeCopy):
    """RESULTS.md is generated: the checked-in file is current, and a stale or missing one is an error."""

    def assert_stale(self, *words):
        check = self.run_tool("build_results_index.py", "--check")
        self.assertEqual(check.returncode, 1, check.stdout + check.stderr)
        gate = self.run_tool("gate_validate.py")
        self.assertEqual(gate.returncode, 1, gate.stdout + gate.stderr)
        errors = json.loads(gate.stdout)["errors"]
        self.assertEqual(len(errors), 1, errors)
        for word in ("RESULTS.md",) + words:
            self.assertIn(word, check.stdout)
            self.assertIn(word, errors[0])

    def test_the_file_in_the_tree_is_current(self):
        r = tool("build_results_index.py", "--check")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_a_changed_title_makes_it_stale_until_written_again(self):
        path = self.root / "story/subjects.json"
        data = json.loads(path.read_text(encoding="utf-8"))
        first = next(iter(data["results"]))
        data["results"][first]["title"] = "A changed | title_for the test"
        path.write_text(json.dumps(data), encoding="utf-8")
        self.assert_stale("differs")
        self.assertEqual(self.run_tool("build_results_index.py").returncode, 0)
        self.assertIn(r"| A changed \| title\_for the test |", (self.root / "RESULTS.md").read_text(encoding="utf-8"))
        for args in (("build_results_index.py", "--check"), ("gate_validate.py",)):
            r = self.run_tool(*args)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_a_missing_file_and_a_missing_source(self):
        (self.root / "RESULTS.md").unlink()
        self.assert_stale("missing")
        (self.root / "story/subjects.json").unlink()
        self.assert_stale("cannot be generated")

    def test_every_result_is_listed_once_per_paper_and_once_per_subject(self):
        text = (self.root / "RESULTS.md").read_text(encoding="utf-8")
        data = json.loads((self.root / "story/subjects.json").read_text(encoding="utf-8"))
        tables, by_subject = text.split("\n## By subject\n")
        for cid, entry in data["results"].items():
            link = "](https://relativityatlas.org/results/%s/)" % cid
            self.assertEqual(tables.count(link), 1, cid)
            self.assertEqual(by_subject.count(link), len(entry["subjects"]), cid)


class Wording(unittest.TestCase):
    def test_replayed_is_defined_by_the_card(self):
        words = gate_validate.load_json(ROOT / "schema/status.json")["statuses"]
        definition = next(s["definition"] for s in words if s["id"] == "replayed")
        self.assertIn("every control failing in the way its card says (exit code, complete record, the named "
                      "fields changed)", definition)

    def test_the_workflow_runs_again_when_a_pull_request_is_edited(self):
        text = (ROOT / ".github/workflows/gate.yml").read_text(encoding="utf-8")
        self.assertIn("\n  pull_request:\n    types: [opened, synchronize, reopened, edited]\n", text)


class Records(unittest.TestCase):
    def load(self, name):
        return gate_validate.load_json(ROOT / name)

    def test_script_relations_have_one_source(self):
        # records/links.json alone relates scripts to results; no result card does
        for card in self.load("records/results.json")["cards"]:
            self.assertNotIn("scripts", card, card["id"])
        self.assertNotIn("scripts", self.load("schema/result.schema.json")["properties"])

    def test_recorded_control_options_are_the_ones_that_failed(self):
        recorded = {s["script"]: s["shipped_control_option"]
                    for s in self.load("records/check-runs/scripts-meta.json")["scripts"]
                    if s.get("shipped_control_option")}
        runs = self.load("records/check-runs/control-runs.json")["runs"]
        self.assertEqual(recorded, {r["script"]: r["option"] for r in runs})
        for r in runs:
            self.assertTrue(r["failed_as_meant"] and r["exit"] != 0, r["script"])


class Repository(unittest.TestCase):
    def test_build_output_is_ignored(self):
        lines = (ROOT / ".gitignore").read_text(encoding="utf-8").split("\n")
        for entry in ("/site/", "/site-build-report/", "__pycache__/"):
            self.assertIn(entry, lines)

    def test_workflow_sets_up_what_its_steps_need(self):
        text = (ROOT / ".github" / "workflows" / "gate.yml").read_text(encoding="utf-8")
        self.assertNotIn("to be done", text)
        for use in re.findall(r"uses: (\S+)", text):
            self.assertRegex(use, r"@v\d+$")
        jobs = dict(zip(*[iter(re.split(r"^  (\w+):.*\n", text.split("\njobs:\n")[1], flags=re.M)[1:])] * 2))
        for name, body in jobs.items():
            needs = [body.find(n) for n in ("build_site.py", "test_site.py") if n in body]
            if needs:
                self.assertIn("actions/setup-node@", body[:min(needs)], name)
        self.assertIn("build_site.py", jobs["site"])
        for tool_name, version in (("Python", "python-version"), ("Node", "node-version")):
            for used in re.findall(r'%s: "([\d.]+)"' % version, text):
                self.assertIn("%s %s" % (tool_name, used), text.split("\non:")[0])

    def test_every_run_tool_has_help(self):
        status = ROOT / "records" / "status.json"
        before = status.stat().st_mtime_ns
        for name in ("build_checks_index.py", "build_results_index.py", "build_site.py","build_status.py", "extract_disclosures.py",
                     "decide.py", "new_revision.py", "pr_scope.py", "gate_replay.py", "gate_validate.py", "test_gate.py", "test_site.py", "test_browser.py"):
            r = tool(name, "--help")
            self.assertEqual(r.returncode, 0, (name, r.stderr))
            self.assertIn("usage", r.stdout.lower(), name)
        self.assertEqual(status.stat().st_mtime_ns, before, "--help rewrote records/status.json")


if __name__ == "__main__":
    unittest.main(verbosity=2)
