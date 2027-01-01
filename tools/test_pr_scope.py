#!/usr/bin/env python3
"""Tests of the scope rule for pull requests. They run only tools/pr_scope.py and git."""
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

TOOL = pathlib.Path(__file__).resolve().parent / "pr_scope.py"
RULE = "A contribution pull request changes one folder under contributions/ and nothing else."


def run(args, cwd=None, env=None):
    return subprocess.run([sys.executable, "-B", str(TOOL)] + args, capture_output=True, text=True,
                          cwd=cwd, env=env, timeout=60)


class Paths(unittest.TestCase):
    def scope(self, *paths):
        with tempfile.TemporaryDirectory() as tmp:
            listing = pathlib.Path(tmp) / "paths"
            listing.write_text("".join(p + "\n" for p in paths), encoding="utf-8")
            return run(["--paths-from", str(listing)])

    def refused(self, paths, offending):
        r = self.scope(*paths)
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
        self.assertEqual(r.stdout.splitlines(), [RULE] + ["  - " + p for p in offending])

    def test_mixed_change_from_the_repository_itself(self):
        paths = ["contributions/EXAMPLE-x/card.json", "schema/contribution.schema.json"]
        cases = ((["--head-repository", "o/n", "--base-repository", "o/n"], 0),
                 (["--head-repository", "fork/n", "--base-repository", "o/n"], 1),
                 (["--head-repository", "o/n"], 1), (["--base-repository", "o/n"], 1),
                 (["--head-repository", "", "--base-repository", ""], 1),
                 (["--head-repository", "O/N", "--base-repository", "o/n"], 1), ([], 1))
        for extra, code in cases:
            with tempfile.TemporaryDirectory() as tmp:
                listing = pathlib.Path(tmp) / "paths"
                listing.write_text("".join(p + "\n" for p in paths), encoding="utf-8")
                r = run(["--paths-from", str(listing)] + extra)
            self.assertEqual(r.returncode, code, " ".join(extra) + ": " + r.stdout + r.stderr)
            if code == 0:
                self.assertTrue(r.stdout.startswith("::warning::Change from a branch of the repository itself"), r.stdout)
                self.assertIn("schema/contribution.schema.json", r.stdout)

    def test_one_folder(self):
        r = self.scope("contributions/a/card.json", "contributions/a/sub/check.py")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_two_folders(self):
        paths = ["contributions/a/card.json", "contributions/b/card.json"]
        self.refused(paths, paths)

    def test_folder_and_record(self):
        self.refused(["contributions/a/card.json", "records/status.json"], ["records/status.json"])

    def test_example_folder(self):
        self.refused(["contributions/EXAMPLE-x/card.json"], ["contributions/EXAMPLE-x/card.json"])

    def test_file_directly_under_contributions(self):
        self.refused(["contributions/a.txt"], ["contributions/a.txt"])

    def test_tool_only(self):
        r = self.scope("tools/x.py")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertEqual(r.stdout.splitlines(), [
            "Not a contribution pull request.",
            "::warning::Maintainer-only paths changed; a green run says nothing about these changes. tools/x.py"])

    def test_readme_only(self):
        self.assertEqual(self.scope("README.md").stdout, "Not a contribution pull request.\n")
        r = self.scope("README.md", "contributions-x/a", "toolsx/b")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertEqual(r.stdout.splitlines(), ["Not a contribution pull request."])


@unittest.skipUnless(shutil.which("git"), "git is not installed")
class Repository(unittest.TestCase):
    def test_real_base(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = pathlib.Path(tmp) / "repo"
            repo.mkdir()
            env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
            env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", GIT_CEILING_DIRECTORIES=tmp)
            settings = ["user.name=test", "user.email=" + "@".join(("test", "example.invalid")),
                        "commit.gpgsign=false", "core.hooksPath=" + os.devnull]

            def git(*args):
                command = ["git"] + [a for s in settings for a in ("-c", s)] + list(args)
                subprocess.run(command, cwd=repo, env=env, check=True, capture_output=True, timeout=60)

            def commit(name):
                path = repo / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("text of %s\n" % name, encoding="utf-8")
                git("add", "-A")
                git("commit", "-q", "-m", name)

            git("init", "-q")
            git("checkout", "-q", "-b", "base")
            commit("records/data.json")
            git("checkout", "-q", "-b", "change")
            commit("contributions/a/card.json")
            r = run(["base"], cwd=repo, env=env)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("contributions/a/", r.stdout)

            # moving a record into the folder also removes it from records/
            git("mv", "records/data.json", "contributions/a/data.json")
            git("commit", "-q", "-m", "move")
            r = run(["base"], cwd=repo, env=env)
            self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
            self.assertEqual(r.stdout.splitlines(), [RULE, "  - records/data.json"])

            r = run(["no-such-ref"], cwd=repo, env=env)
            self.assertEqual(r.returncode, 2, r.stdout + r.stderr)
            self.assertNotIn("Not a contribution", r.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)
