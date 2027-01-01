"""The folder of the site under test, shared by test_site.py and test_browser.py.

The generated site is not part of the repository: ATLAS_SITE names an existing build, and without it one is
built from the records into a temporary folder (needs node).
"""
import atexit
import os
import subprocess
import sys
import tempfile
from pathlib import Path

TOOLS = Path(__file__).resolve().parent


def folder(env=None):
    env = os.environ if env is None else env
    if env.get("ATLAS_SITE"):
        return Path(env["ATLAS_SITE"]).resolve()
    tmp = tempfile.TemporaryDirectory()
    atexit.register(tmp.cleanup)
    out = Path(tmp.name).resolve() / "site"
    run = subprocess.run([sys.executable, "-B", str(TOOLS / "build_site.py"), "--out", str(out)],
                         capture_output=True, text=True)
    if run.returncode != 0:
        raise RuntimeError("ATLAS_SITE is not set and the site could not be built (node is needed):\n"
                           + run.stdout + run.stderr)
    return out
