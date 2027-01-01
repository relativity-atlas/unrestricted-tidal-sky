#!/usr/bin/env python3
"""A control must fail for its stated reason. Set GATE_NO_EXEC=1 to skip the tests that execute the example's
check script (CI does so on pull requests, where the example folder is contributed code)."""
import json
import os
import pathlib
import shutil
import sys
import tempfile
import unittest

TOOLS = pathlib.Path(__file__).resolve().parent
ROOT = TOOLS.parent
sys.path.insert(0, str(TOOLS))
sys.dont_write_bytecode = True
import gate_replay  # noqa: E402
import gate_validate  # noqa: E402

GOOD = ROOT / "contributions" / "EXAMPLE-reconstruction"
NO_EXEC = os.environ.get("GATE_NO_EXEC") == "1"
CHANGED = ["multiplicity_at_infinity", "multiplicity_at_zero", "p"]
PREFIX = "control 0 (Set p to 1/100.): "


def edit_json(path, mutate):
    data = json.loads(path.read_text(encoding="utf-8"))
    mutate(data)
    path.write_text(json.dumps(data), encoding="utf-8")


def control(**changes):
    return lambda folder: edit_json(folder / "card.json", lambda card: card["controls"][0].update(changes))


def script(old, new):
    def plant(folder):
        path = folder / "check.py"
        text = path.read_text(encoding="utf-8")
        if text.count(old) != 1:
            raise AssertionError("plant does not apply: %r" % old)
        path.write_text(text.replace(old, new), encoding="utf-8")
    return plant


INPUT_ERROR = script("    p = Fraction(0)\n",
                     "    if argv:\n"
                     "        print(json.dumps({\"STATUS\": \"FAIL\", \"error\": \"input file missing\"}))\n"
                     "        return 2\n"
                     "    p = Fraction(0)\n")


def planted(*plants, run):
    with tempfile.TemporaryDirectory() as tmp:
        folder = pathlib.Path(tmp) / "case"
        shutil.copytree(GOOD, folder, ignore=shutil.ignore_patterns("__pycache__"))
        for plant in plants:
            plant(folder)
        return run(folder)


class CardFields(unittest.TestCase):
    def test_control_without_exit_or_differs_in_is_rejected(self):
        for field in ("exit", "differs_in"):
            def plant(folder):
                edit_json(folder / "card.json", lambda card: card["controls"][0].pop(field))
            errors = planted(plant, run=lambda f: gate_validate.validate(ROOT, [f]))["errors"]
            self.assertTrue(any("missing required field '%s'" % field in e for e in errors), errors)

    def test_wrong_types_are_rejected(self):
        for changes in ({"exit": "1"}, {"exit": True}, {"differs_in": []}, {"differs_in": [""]}):
            errors = planted(control(**changes), run=lambda f: gate_validate.validate(ROOT, [f]))["errors"]
            self.assertTrue(errors, changes)


@unittest.skipIf(NO_EXEC, "GATE_NO_EXEC=1")
class Controls(unittest.TestCase):
    def problems(self, *plants):
        result = planted(*plants, run=gate_replay.replay)
        self.assertEqual(result["STATUS"], "FAIL", result)
        return result["problems"]

    def test_unchanged_example_passes(self):
        result = planted(run=gate_replay.replay)
        self.assertEqual((result["STATUS"], result["problems"]), ("PASS", []))
        self.assertEqual(result["controls"][0]["differs_in_observed"], CHANGED)

    def test_wrong_exit_code(self):
        self.assertEqual(self.problems(control(exit=3)),
                         [PREFIX + "ended with exit code 1, but the card says 3"])

    def test_no_json(self):
        # an unknown argument: a usage error with the card's exit code and nothing on stdout
        self.assertEqual(self.problems(control(command=["python3", "check.py", "--bogus"])),
                         [PREFIX + "stdout is not one JSON object"])

    def test_status_not_fail(self):
        plant = script('else "FAIL"', 'else "ERROR"')
        self.assertEqual(self.problems(plant), [PREFIX + "record STATUS is 'ERROR', required \"FAIL\""])

    def test_input_error_has_no_values(self):
        lacks = (PREFIX + "the control did not complete: values lacks "
                 "'multiplicity_at_infinity', 'multiplicity_at_zero', 'p'")
        self.assertEqual(self.problems(INPUT_ERROR),
                         [PREFIX + "ended with exit code 2, but the card says 1", lacks])
        # with the matching exit code the missing values alone still refuse it
        self.assertEqual(self.problems(INPUT_ERROR, control(exit=2)), [lacks])

    def test_unchanged_field(self):
        def constant(folder):
            edit_json(folder / "expected.json", lambda data: data["values"].update(degree=4))
        plant = script('"values": {', '"values": {"degree": 4, ')
        self.assertEqual(self.problems(constant, plant, control(differs_in=["p", "degree"])),
                         [PREFIX + "field 'degree' is unchanged: the control did not change what it says it changes"])

    def test_field_that_does_not_exist(self):
        self.assertEqual(self.problems(control(differs_in=["p", "no_such_field"])),
                         [PREFIX + "differs_in names field 'no_such_field', which does not exist in the expected "
                                   "record's values"])

    def test_extra_value(self):
        plant = script('"values": {', '"values": {**({"note": 1} if argv else {}), ')
        self.assertEqual(self.problems(plant), [PREFIX + "the control did not complete: values has extra 'note'"])

    def test_timeout(self):
        def quick(folder):
            edit_json(folder / "card.json", lambda card: card["check"].update(runtime_minutes_max=0.05))
        plant = script("    p = Fraction(0)\n",
                       "    if argv:\n        __import__('time').sleep(30)\n    p = Fraction(0)\n")
        self.assertEqual(self.problems(quick, plant), [PREFIX + "did not finish within 0.05 minute(s)"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
