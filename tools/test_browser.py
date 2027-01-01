#!/usr/bin/env python3
"""Script checks for the built site.

1. Every .js file of the site parses (node --check).
2. A headless browser loads a few pages from a local server and reports no script error. A page counts only if
   the browser ended with exit 0 and the DOM it printed carries the <title> of that page; otherwise the test fails.
3. Controls: a deliberately broken script is caught by both checks, and a browser that does not run is not a pass.

Usage:
    [ATLAS_SITE=DIR] /usr/bin/python3 tools/test_browser.py

Without ATLAS_SITE the site is built into a temporary folder (needs node).

Needs `node` for 1 and a Chrome/Chromium binary for 2 (CHROME=path overrides the default).
A missing tool is reported as a skipped test, never as a pass.
"""
import functools
import html
import http.server
import os
import re
import shutil
import socketserver
import subprocess
import sys
import tempfile
import threading
import unittest
from pathlib import Path
from unittest import mock

TOOLS = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(TOOLS))
import site_under_test  # noqa: E402

SITE = None  # set by setUpModule, so that --help builds nothing
NODE = shutil.which("node")
CHROME = os.environ.get("CHROME") or next(
    (p for p in (
        "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
        shutil.which("chromium") or "",
        shutil.which("chromium-browser") or "",
        shutil.which("google-chrome") or "",
    ) if p and os.path.exists(p)), None)
def pages(site):
    found = ["/", "/method/", "/results/", "/results/uts-theorem-5/", "/checks/", "/open/"]
    # The guide and the questions page are optional; load them when the site has them.
    found += [p for p in ("/guide/", "/faq/") if (site / p.strip("/") / "index.html").is_file()]
    return found + ["/guide/%s/" % p.parent.name for p in sorted(site.glob("guide/*/index.html"))]


def setUpModule():
    global SITE
    SITE = site_under_test.folder()


def js_files(root):
    return sorted(p for p in Path(root).rglob("*.js"))


def node_check(path):
    r = subprocess.run([NODE, "--check", str(path)], capture_output=True, text=True)
    return r.returncode, (r.stderr or r.stdout).strip()


class _Quiet(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *a):
        pass


def serve(root):
    handler = functools.partial(_Quiet, directory=str(root))
    httpd = socketserver.TCPServer(("127.0.0.1", 0), handler)
    t = threading.Thread(target=httpd.serve_forever, daemon=True)
    t.start()
    return httpd, httpd.server_address[1]


def title_of(text):
    """The text of the first <title>, or None."""
    found = re.search(r"<title[^>]*>(.*?)</title>", text, re.S)
    return " ".join(html.unescape(found.group(1)).split()) if found else None


def page_title(site, page):
    return title_of((Path(site) / page.strip("/") / "index.html").read_text(encoding="utf-8"))


def console_errors(port, page, title):
    """Return the browser's console lines that report a script error on this page. AssertionError if the browser
    did not run or did not load the page with this title: then "no error line" would say nothing."""
    if not title:
        raise AssertionError("%s: the page has no <title> to recognise it by" % page)
    with tempfile.TemporaryDirectory() as prof:
        try:
            r = subprocess.run(
                [CHROME, "--headless=new", "--disable-gpu", "--no-first-run",
                 # never touch the operating system's keychain or password store (on macOS a missing
                 # keychain would otherwise open a system dialog)
                 "--use-mock-keychain", "--password-store=basic",
                 "--user-data-dir=" + prof, "--enable-logging=stderr", "--v=0",
                 "--virtual-time-budget=4000", "--dump-dom",
                 "http://127.0.0.1:%d%s" % (port, page)],
                capture_output=True, encoding="utf-8", errors="replace", timeout=120)
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise AssertionError("the browser did not run on %s (%s)" % (page, type(exc).__name__))
    if r.returncode != 0:
        raise AssertionError("the browser ended with exit %s on %s: %s" % (r.returncode, page, r.stderr[-500:]))
    if title_of(r.stdout) != title:
        raise AssertionError("the browser did not load %s: expected the title %r, got %r"
                             % (page, title, title_of(r.stdout)))
    bad = []
    for line in r.stderr.splitlines():
        if "CONSOLE" in line and ("Uncaught" in line or "SyntaxError" in line
                                  or "ReferenceError" in line or "TypeError" in line):
            bad.append(line.strip()[:300])
    return bad


class ScriptSyntax(unittest.TestCase):
    @unittest.skipUnless(NODE, "node not found")
    def test_every_script_parses(self):
        files = js_files(SITE)
        self.assertTrue(files, "no .js files found under %s" % SITE)
        failures = []
        for f in files:
            code, msg = node_check(f)
            if code != 0:
                failures.append("%s: %s" % (f.relative_to(SITE), msg.splitlines()[-1] if msg else code))
        self.assertEqual(failures, [])

    @unittest.skipUnless(NODE, "node not found")
    def test_control_broken_script_is_caught(self):
        with tempfile.TemporaryDirectory() as d:
            bad = Path(d) / "bad.js"
            bad.write_text("const a=['it's broken'];\n", encoding="utf-8")
            code, _ = node_check(bad)
            self.assertNotEqual(code, 0)


class BrowserLoad(unittest.TestCase):
    @unittest.skipUnless(CHROME, "no Chrome/Chromium binary found")
    def test_pages_load_without_script_errors(self):
        httpd, port = serve(SITE)
        try:
            found = {}
            for page in pages(SITE):
                errs = console_errors(port, page, page_title(SITE, page))
                if errs:
                    found[page] = errs
            self.assertEqual(found, {})
        finally:
            httpd.shutdown()
            httpd.server_close()

    @unittest.skipUnless(CHROME, "no Chrome/Chromium binary found")
    def test_control_broken_page_is_caught(self):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "index.html").write_text(
                "<!doctype html><html><head><title>t</title></head><body>"
                "<script>const a=['it's broken'];</script></body></html>", encoding="utf-8")
            httpd, port = serve(d)
            try:
                self.assertTrue(console_errors(port, "/", "t"))
            finally:
                httpd.shutdown()
                httpd.server_close()

    def test_control_a_browser_that_does_not_run_is_not_a_pass(self):
        # /usr/bin/false: never starts a page; /usr/bin/true: exit 0, prints nothing; the last: no such program
        for program, needle in (("/usr/bin/false", "ended with exit 1"), ("/usr/bin/true", "did not load /"),
                                ("/no/such/browser", "did not run on /")):
            with mock.patch.dict(globals(), {"CHROME": program}):
                with self.assertRaises(AssertionError) as caught:
                    console_errors(9, "/", "t")
            self.assertIn(needle, str(caught.exception))

    @unittest.skipUnless(CHROME, "no Chrome/Chromium binary found")
    def test_control_another_page_is_not_a_pass(self):
        with tempfile.TemporaryDirectory() as d:
            (Path(d) / "index.html").write_text("<!doctype html><title>t</title>", encoding="utf-8")
            httpd, port = serve(d)
            try:
                self.assertEqual(console_errors(port, "/", "t"), [])
                with self.assertRaises(AssertionError) as caught:
                    console_errors(port, "/nosuch/", "t")  # the server answers with its own error page
                self.assertIn("did not load /nosuch/", str(caught.exception))
            finally:
                httpd.shutdown()
                httpd.server_close()


if __name__ == "__main__":
    unittest.main(verbosity=1)
