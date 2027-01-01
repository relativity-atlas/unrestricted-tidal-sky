#!/usr/bin/env python3
"""Check that a contribution pull request changes one folder under contributions/. Standard library only.

usage: pr_scope.py BASE               compare BASE...HEAD with git, in the current directory
       pr_scope.py --paths-from FILE  read the changed paths from FILE, one per line
       --head-repository NAME --base-repository NAME
                                      the repository the pull request's branch lies in, and the repository
                                      it is to be merged into (owner/name, as GitHub reports them)

A pull request from a branch of the repository itself can only be made by an account with write access.
When both names are given and equal, such a pull request may change an example together with the tools or
the schema that the example illustrates; it gets a warning instead of a refusal. A pull request from a fork
is always held to the rule.

Exit 0: in scope, or not a contribution pull request. Exit 1: out of scope. Exit 2: the paths could not be read.
"""
import argparse
import subprocess
import sys

RULE = "A contribution pull request changes one folder under contributions/ and nothing else."
MAINTAINER_ONLY = ("records", "schema", "tools", "checks", ".github")
WARNING = "Maintainer-only paths changed; a green run says nothing about these changes."
MIXED = "Change from a branch of the repository itself that touches contributions/ together with other paths, or an example:"


def git_paths(base):
    """Changed paths. A rename counts as both its old and its new path (--no-renames)."""
    if base.startswith("-"):
        raise ValueError("BASE must be a ref")
    out = subprocess.run(["git", "-c", "diff.relative=false", "diff", "--name-only", "--no-renames",
                          "--ignore-submodules=none", "-z", base + "...HEAD", "--"],
                         stdout=subprocess.PIPE, check=True).stdout
    return [p.decode("utf-8", "backslashreplace") for p in out.split(b"\0") if p]


def folder_of(path):
    """The name X if the path lies inside contributions/X/, else None."""
    parts = path.split("/")
    return parts[1] if len(parts) > 2 and parts[0] == "contributions" else None


def shown(path):
    """A path on one line: control characters are escaped, so that a name cannot start a new output line."""
    return "".join(c if c.isprintable() else repr(c)[1:-1] for c in path)


def judge(paths, same_repository=False):
    """Return (exit code, lines to print)."""
    if any(p.split("/")[0] == "contributions" for p in paths):
        names = {folder_of(p) for p in paths} - {None}
        names = {n for n in names if not n.startswith("EXAMPLE-")}
        only = names.pop() if len(names) == 1 else None
        offending = [p for p in paths if only is None or folder_of(p) != only]
        if offending and same_repository:
            return 0, ["::warning::%s %s" % (MIXED, ", ".join(shown(p) for p in offending).replace("%", "%25"))]
        if offending:
            return 1, [RULE] + ["  - " + shown(p) for p in offending]
        return 0, ["Contribution pull request: every change is inside contributions/%s/." % shown(only)]
    lines = ["Not a contribution pull request."]
    listed = [shown(p) for p in paths if "/" in p and p.split("/")[0] in MAINTAINER_ONLY]
    if listed:
        # "%" is the escape character of the annotation syntax
        lines.append("::warning::%s %s" % (WARNING, ", ".join(listed).replace("%", "%25")))
    return 0, lines


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("base", nargs="?", metavar="BASE")
    ap.add_argument("--paths-from", metavar="FILE")
    ap.add_argument("--head-repository", default="", metavar="NAME")
    ap.add_argument("--base-repository", default="", metavar="NAME")
    args = ap.parse_args(argv)
    if (args.base is None) == (args.paths_from is None):
        ap.error("give either BASE or --paths-from FILE")
    try:
        if args.paths_from is None:
            paths = git_paths(args.base)
        else:
            with open(args.paths_from, encoding="utf-8") as handle:
                paths = [line.rstrip("\r\n") for line in handle if line.rstrip("\r\n")]
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        print("pr_scope: the changed paths could not be read (%s)" % type(exc).__name__, file=sys.stderr)
        return 2
    same = bool(args.head_repository) and args.head_repository == args.base_repository
    code, lines = judge(paths, same)
    print("\n".join(lines))
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
