#!/usr/bin/env python3
"""Checks on a generated site (standard library only).

    ATLAS_SITE=DIR [ATLAS_REAL=1] [ATLAS_RECORDS=DIR] /usr/bin/python3 tools/test_site.py

Without ATLAS_SITE the site is built into a temporary folder. ATLAS_REAL=1 also forbids fixture markers.
"""
import collections
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
import urllib.parse
from html.parser import HTMLParser
from pathlib import Path

sys.dont_write_bytecode = True
TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
import site_under_test  # noqa: E402
import texhtml  # noqa: E402
from tree_copy import TreeCopy  # noqa: E402

SITE = None  # set by setUpModule, so that --help builds nothing
REAL = os.environ.get("ATLAS_REAL", "") == "1"
TEXT_SUFFIXES = {".html", ".txt", ".json", ".xml", ".css", ".js", ".svg", ""}
EMAIL = re.compile(r"@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)*\.[A-Za-z]{2,}")
FORBIDDEN = ["noindex", "noarchive", "/Us" "ers/", "localhost", "lorem", "private", "rehearsal", "submitted to"]


class Page(HTMLParser):
    def __init__(self, text):
        super().__init__(convert_charrefs=True)
        self.h1 = 0
        self.titles, self.descriptions, self.canonicals, self.jsonld = [], [], [], []
        self.links, self.loads, self.ids, self.inline_scripts = [], [], set(), 0
        self.result_items = 0
        self._capture = None
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if a.get("id"):
            self.ids.add(a["id"])
        if tag == "h1":
            self.h1 += 1
        elif tag == "title" and not self.titles:
            self.titles.append("")
            self._capture = self.titles
        elif tag == "meta" and a.get("name") == "description":
            self.descriptions.append(a.get("content", ""))
        elif tag == "script":
            if a.get("type") == "application/ld+json":
                self.jsonld.append("")
                self._capture = self.jsonld
            elif a.get("src"):
                self.loads.append(a["src"])
            else:
                self.inline_scripts += 1
        elif tag == "a" and a.get("href"):
            self.links.append(a["href"])
        elif tag == "link" and a.get("href"):
            if a.get("rel") == "canonical":
                self.canonicals.append(a["href"])
            else:
                self.loads.append(a["href"])
        for name in ("src", "srcset", "poster", "data", "action"):
            if tag != "script" and a.get(name):
                self.loads.append(a[name])
        if "result-item" in (a.get("class") or "").split():
            self.result_items += 1

    def handle_endtag(self, tag):
        if tag in ("title", "script"):
            self._capture = None

    def handle_data(self, data):
        if self._capture is not None:
            self._capture[-1] += data


def pages(root):
    return {p.relative_to(root).as_posix(): Page(p.read_text(encoding="utf-8")) for p in sorted(root.rglob("*.html"))}


def base_of(root):
    m = re.search(r"Sitemap: (\S+)/sitemap\.xml", (root / "robots.txt").read_text(encoding="utf-8"))
    return m.group(1) if m else ""


def check_links(root):
    problems, all_pages, base = [], pages(root), base_of(root)
    prefix = urllib.parse.urlparse(base).path.rstrip("/")

    def resolve(source, href):
        if base and href.startswith(base + "/"):
            href = prefix + href[len(base):]
        u = urllib.parse.urlparse(href)
        if u.scheme or u.netloc:
            return
        path = urllib.parse.unquote(u.path)
        if not path:
            rel = source
        elif path.startswith("/"):
            rel = path[len(prefix):].lstrip("/") if prefix else path.lstrip("/")
        else:
            rel = os.path.normpath(os.path.join(os.path.dirname(source), path))
        if rel in ("", ".") or path.endswith("/"):
            rel = (rel.rstrip("/.") + "/index.html").lstrip("/")
        if not (root / rel).is_file():
            problems.append("%s -> %s: no such file" % (source, href))
        elif u.fragment and rel in all_pages and u.fragment not in all_pages[rel].ids:
            problems.append("%s -> %s: no such anchor" % (source, href))

    for name, page in all_pages.items():
        for href in page.links + page.loads:
            resolve(name, href)
    for css in root.rglob("*.css"):
        for ref in re.findall(r"url\(\s*[\"']?([^)\"']+)", css.read_text(encoding="utf-8")):
            resolve(css.relative_to(root).as_posix(), ref)
    for name in ("llms.txt", "atlas.json", "llms-full.txt"):
        for url in re.findall(re.escape(base) + r"/[^\s\"')\]:,]*", (root / name).read_text(encoding="utf-8")):
            resolve("index.html", url.rstrip("."))
    return problems


def check_heads(root):
    problems, titles = [], {}
    for name, p in pages(root).items():
        if p.h1 != 1:
            problems.append("%s: %d h1" % (name, p.h1))
        if len(p.titles) != 1 or not p.titles[0].strip():
            problems.append("%s: no title" % name)
        else:
            titles.setdefault(p.titles[0], []).append(name)
        if len(p.descriptions) != 1 or not p.descriptions[0].strip():
            problems.append("%s: description" % name)
        if len(p.canonicals) != 1:
            problems.append("%s: canonical" % name)
        if len(p.jsonld) != 1:
            problems.append("%s: JSON-LD missing" % name)
        for block in p.jsonld:
            try:
                json.loads(block)
            except ValueError:
                problems.append("%s: JSON-LD does not parse" % name)
        text = (root / name).read_text(encoding="utf-8")
        for tag in ('property="og:title"', 'property="og:image"', 'name="twitter:card"'):
            if tag not in text:
                problems.append("%s: %s missing" % (name, tag))
    problems += ["title used by %s" % ", ".join(v) for v in titles.values() if len(v) > 1]
    return problems


def check_sitemap(root):
    base = base_of(root)
    listed = re.findall(r"<loc>([^<]*)</loc>", (root / "sitemap.xml").read_text(encoding="utf-8"))
    wanted = [base + "/" + re.sub(r"index\.html$", "", n) for n in pages(root) if n != "404.html"]
    problems = ["not listed: %s" % u for u in set(wanted) - set(listed)]
    problems += ["listed but not generated: %s" % u for u in set(listed) - set(wanted)]
    if len(listed) != len(set(listed)):
        problems.append("duplicate sitemap entries")
    return problems


PLACEHOLDER = re.compile(r"\{\{\s*(sky|grid|steps|citations|repo_url|figure|guide_teaser)\b")


def check_words(root, real):
    words = FORBIDDEN + (["FIXTURE", "{{"] if real else [])
    problems = []
    for path in sorted(root.rglob("*")):
        if not path.is_file() or path.suffix not in TEXT_SUFFIXES:
            continue
        rel = path.relative_to(root).as_posix()
        text = path.read_text(encoding="utf-8")
        for word in words:
            # "{{" occurs legitimately in TeX sources and scripts; look for unfilled placeholders only.
            if word == "{{":
                hit = PLACEHOLDER.search(text)
            else:
                hit = word.lower() in text.lower()
            if hit:
                problems.append("%s: contains %r" % (rel, word))
        if EMAIL.search(text):
            problems.append("%s: e-mail pattern %r" % (rel, EMAIL.search(text).group(0)))
    return problems


def check_external(root):
    problems = []
    for name, p in pages(root).items():
        for url in p.loads:
            u = urllib.parse.urlparse(url)
            if u.scheme or u.netloc:
                problems.append("%s loads %s" % (name, url))
        if p.inline_scripts:
            problems.append("%s: inline script (blocked by the policy)" % name)
    for path in list(root.rglob("*.css")) + list(root.rglob("*.js")) + list(root.rglob("*.svg")):
        text = path.read_text(encoding="utf-8")
        if path.name != "katex.min.js" and re.search(r"url\(\s*[\"']?(https?:)?//|@import|fetch\(|XMLHttpRequest|sendBeacon", text):
            problems.append("%s: external or network access" % path.name)
    return problems


def check_count(root, records=None):
    atlas = json.loads((root / "atlas.json").read_text(encoding="utf-8"))
    shown = pages(root)["results/index.html"].result_items
    counts = {"atlas.json": len(atlas["results"]), "card.json": len(list(root.glob("results/*/card.json")))}
    if records:
        data = json.loads((Path(records) / "results.json").read_text(encoding="utf-8"))
        counts["records"] = len(data["cards"] if isinstance(data, dict) else data)
    return ["/results/ shows %d, %s has %d" % (shown, k, v) for k, v in counts.items() if v != shown]


def luminance(colour):
    colour = colour.lstrip("#")
    if len(colour) == 3:
        colour = "".join(c * 2 for c in colour)
    channels = [int(colour[i:i + 2], 16) / 255 for i in (0, 2, 4)]
    r, g, b = [c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4 for c in channels]
    return 0.2126 * r + 0.7152 * g + 0.0722 * b


def contrast(a, b):
    hi, lo = sorted((luminance(a), luminance(b)), reverse=True)
    return (hi + 0.05) / (lo + 0.05)


def palette(css):
    """The one palette of the site: light for every visitor, with no block that follows the device setting."""
    blocks = re.findall(r":root\{(.*?)\}", css, re.S)
    if len(blocks) != 1 or "prefers-color-scheme" in css or not blocks[0].startswith("color-scheme:light;"):
        raise AssertionError("the style sheet must hold exactly one palette, declared light")
    return dict(re.findall(r"--([a-z-]+):(#[0-9a-fA-F]{3,6})", blocks[0]))


def contrast_pairs(css):
    rows = []
    for mode, t in (("light", palette(css)),):
        for fg, bg in (("text", "bg"), ("strong", "bg"), ("muted", "bg"), ("link", "bg"), ("accent", "bg"),
                       ("text", "panel"), ("muted", "panel"), ("link", "panel"), ("accent", "panel"),
                       ("text", "code"), ("button-text", "button-bg")):
            rows.append((mode, fg, bg, t[fg], t[bg], round(contrast(t[fg], t[bg]), 2)))
    for fg, bg in (("#e8f2f4", "#071d2b"), ("#8ce4d3", "#071d2b"), ("#ffc37b", "#071d2b"), ("#d5e7ee", "#071d2b"),
                   ("#c7e9ef", "#071d2b"), ("#ffc989", "#071d2b"), ("#dbedee", "#071d2b"), ("#102a31", "#8ce4d3")):
        rows.append(("sky widget", fg, bg, fg, bg, round(contrast(fg, bg), 2)))
    return rows


class SiteTest(unittest.TestCase):
    def setUp(self):
        self.assertTrue((SITE / "index.html").is_file(), "no generated site at ATLAS_SITE")

    def test_links(self):
        self.assertEqual(check_links(SITE), [])

    def test_heads(self):
        self.assertEqual(check_heads(SITE), [])

    def test_sitemap(self):
        self.assertEqual(check_sitemap(SITE), [])

    def test_words(self):
        self.assertEqual(check_words(SITE, REAL), [])

    def test_no_external_loads(self):
        self.assertEqual(check_external(SITE), [])

    def test_result_count(self):
        self.assertEqual(check_count(SITE, os.environ.get("ATLAS_RECORDS")), [])

    def test_contrast(self):
        rows = contrast_pairs((SITE / "assets/style.css").read_text(encoding="utf-8"))
        self.assertEqual([r for r in rows if r[5] < 4.5], [])


class CatalogueTest(unittest.TestCase):
    """Checks page, status, script relations and printed-order links."""

    def results(self):
        found = {p.parent.name: p.read_text(encoding="utf-8") for p in sorted(SITE.glob("results/*/index.html"))}
        self.assertTrue(found)
        return found

    def test_checks_page(self):
        text = (SITE / "checks/index.html").read_text(encoding="utf-8")
        self.assertEqual(len(re.findall(r'<tr class="check-row"', text)), 25)
        self.assertIn("nothing more.", text)
        atlas = json.loads((SITE / "atlas.json").read_text(encoding="utf-8"))
        self.assertEqual(len(atlas["checks"]), 25)
        for script in atlas["checks"]:
            self.assertTrue((TOOLS.parent / script["path"]).is_file(), script["path"])
        base = base_of(SITE)
        for name in ("llms.txt", "sitemap.xml"):
            self.assertIn(base + "/checks/", (SITE / name).read_text(encoding="utf-8"), name)
        self.assertRegex((SITE / "index.html").read_text(encoding="utf-8"), r'<nav [^>]*>.*href="[^"]*/checks/"')

    def test_status(self):
        for cid, text in self.results().items():
            block = re.search(r'<section class="status".*?</section>', text, re.S)
            self.assertTrue(block, cid)
            self.assertIn("<strong>stated</strong>", block.group(0), cid)
            self.assertIn(closing_sentence(recorded_statuses()[cid]), block.group(0), cid)
            card = json.loads((SITE / "results" / cid / "card.json").read_text(encoding="utf-8"))
            self.assertEqual(card["status"][0]["status"], "stated", cid)

    def test_status_filter(self):
        text = (SITE / "results/index.html").read_text(encoding="utf-8")
        select = re.search(r'<select data-filter="status">.*?</select>', text, re.S)
        self.assertTrue(select)
        atlas = json.loads((SITE / "atlas.json").read_text(encoding="utf-8"))
        occurring = {e["status"] for c in atlas["results"] for e in c["status"]}
        self.assertEqual(set(re.findall(r'<option value="([^"]+)"', select.group(0))), occurring)
        self.assertEqual(text.count('data-status="stated'), text.count('class="result-item"'))

    def test_old_script_sentence_gone(self):
        for path in SITE.rglob("*.html"):
            self.assertNotIn("No script README names this result.", path.read_text(encoding="utf-8"), path.name)

    def test_previous_and_next(self):
        atlas = json.loads((SITE / "atlas.json").read_text(encoding="utf-8"))
        results = self.results()
        for paper in ("uts", "letter"):
            ids = [c["id"] for c in atlas["results"] if c["paper"] == paper]
            for at, cid in enumerate(ids):
                for rel, other in (("prev", at - 1), ("next", at + 1)):
                    found = re.findall(r'rel="%s" href="[^"]*/results/([^/"]+)/"' % rel, results[cid])
                    self.assertEqual(found, [ids[other]] if 0 <= other < len(ids) else [], cid)


class NegativeControls(unittest.TestCase):
    """Each check must report a deliberately broken site."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = root = Path(self.tmp.name)
        bad = ('<html><head><title>T</title><meta name="robots" content="noindex">'
               '<script type="application/ld+json">{broken</script><link rel="stylesheet" href="https://example.org/a.css">'
               '</head><body><h1>a</h1><h1>b</h1><a href="/missing/">x</a> <a href="#nowhere">y</a> FIXTURE lorem '
               'someone' + '@' + 'example.org /Us' 'ers/x localhost private rehearsal submitted to {{sky}}</body></html>')
        (root / "index.html").write_text(bad, encoding="utf-8")
        (root / "other.html").write_text(bad, encoding="utf-8")
        (root / "results").mkdir()
        (root / "results/index.html").write_text('<li class="result-item">x</li>', encoding="utf-8")
        (root / "atlas.json").write_text('{"results": []}', encoding="utf-8")
        (root / "llms.txt").write_text("", encoding="utf-8")
        (root / "llms-full.txt").write_text("", encoding="utf-8")
        (root / "robots.txt").write_text("Sitemap: https://site.test/sitemap.xml\n", encoding="utf-8")
        (root / "sitemap.xml").write_text("<loc>https://site.test/gone/</loc>", encoding="utf-8")

    def tearDown(self):
        self.tmp.cleanup()

    def test_links_fail(self):
        found = " ".join(check_links(self.root))
        self.assertIn("/missing/", found)
        self.assertIn("#nowhere", found)

    def test_heads_fail(self):
        found = " ".join(check_heads(self.root))
        for piece in ("2 h1", "canonical", "description", "does not parse", "title used by"):
            self.assertIn(piece, found)

    def test_sitemap_fails(self):
        self.assertTrue(check_sitemap(self.root))

    def test_words_fail(self):
        found = " ".join(check_words(self.root, True))
        for word in FORBIDDEN + ["FIXTURE", "{{", "e-mail"]:
            if word != "noarchive":
                self.assertIn(word, found)

    def test_external_fails(self):
        self.assertTrue(check_external(self.root))

    def test_count_fails(self):
        self.assertTrue(check_count(self.root))


FIXTURE_PITCH = "## Opening\n\nA small opening block.\n"


def readme_carries(pitch, readme):
    return pitch.strip() in readme


def llms_carries(pitch, llms):
    """Every heading, paragraph and bullet of the opening block, line for line."""
    lines = llms.split("\n")
    return all(line in lines for line in pitch.split("\n") if line.strip())


def markdown_words(text):
    return " ".join(re.sub(r"(?m)^(?:#+|-) |\*", "", text).split())


def home_carries(pitch, page):
    found = re.findall(r'<section class="pitch">(.*?)</section>', page, re.S)
    if len(found) != 1:
        return False
    text = re.sub(r"</?(?:h2|p|ul|li)\b[^>]*>", " ", found[0])
    return " ".join(plain_text(text).split()) == markdown_words(pitch)


class PitchTest(unittest.TestCase):
    """story/pitch.md is the one source of the opening block; its three carriers must not drift from it."""

    def carriers(self):
        root = TOOLS.parent
        return ((readme_carries, (root / "README.md").read_text(encoding="utf-8")),
                (llms_carries, (SITE / "llms.txt").read_text(encoding="utf-8")),
                (home_carries, (SITE / "index.html").read_text(encoding="utf-8")))

    def pitch(self):
        return (TOOLS.parent / "story/pitch.md").read_text(encoding="utf-8")

    def test_carriers_match_source(self):
        for check, carrier in self.carriers():
            with self.subTest(check.__name__):
                self.assertTrue(check(self.pitch(), carrier))

    def test_one_changed_word_is_caught(self):
        with tempfile.TemporaryDirectory() as tmp:
            copy = Path(tmp) / "pitch.md"
            lines = [x for x in self.pitch().split("\n") if x.strip() and not x.startswith("#")]
            self.assertTrue(lines)
            for line in lines:  # one word of each paragraph and bullet in turn
                altered = re.sub(r"[A-Za-z]{4,}", "altered", line, count=1)
                self.assertNotEqual(altered, line)
                copy.write_text(self.pitch().replace(line, altered), encoding="utf-8")
                changed = copy.read_text(encoding="utf-8")
                for check, carrier in self.carriers():
                    with self.subTest(check.__name__, line=line[:40]):
                        self.assertFalse(check(changed, carrier))

    def test_full_text_carries_it_once(self):
        self.assertEqual((SITE / "llms-full.txt").read_text(encoding="utf-8").count(self.pitch().strip()), 1)

    def test_home_has_it_after_the_sky_section(self):
        page = (SITE / "index.html").read_text(encoding="utf-8")
        sections = re.findall(r"<section\b[^>]*>", page)
        self.assertEqual(sections[0], '<section class="hero">')
        sky = next(i for i, x in enumerate(sections) if 'id="sky"' in x)
        self.assertEqual(sections[sky + 1], '<section class="pitch">')  # the question and the sky figure come first


class GeneratorControls(unittest.TestCase):
    """The build gate must stop on bad TeX and unresolved references, and must not leave --out."""

    def build(self, mutate, extra=()):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            records, story = tmp / "records", tmp / "story"
            records.mkdir()
            story.mkdir()
            card = {"id": "uts-theorem-1", "paper": "uts", "kind": "theorem", "number": "1", "label": "thm:a",
                    "title": None, "pdf_page": 1, "section": {"number": "1", "title": "s"}, "statement_tex": "\\(x\\)",
                    "grid": {"domains": [], "questions": []}, "scripts": []}
            data = {"results": {"cards": [card]}, "open": {"cells": []}, "method": {"six_steps": []},
                    "figures": {"figures": []}, "macros": {"macros": []}, "bibliography": {"entries": []}}
            frags = {n: "<!--\ntitle: %s\ndescription: d %s\n-->\n<h1>%s</h1>\n" % (n, n, n)
                     for n in ("home", "method", "contribute", "about", "papers")}
            mutate(card, frags)
            for name, value in data.items():
                (records / (name + ".json")).write_text(json.dumps(value), encoding="utf-8")
            for name, value in frags.items():
                (story / (name + ".html")).write_text(value, encoding="utf-8")
            (story / "pitch.md").write_text(FIXTURE_PITCH, encoding="utf-8")
            out = tmp / "out"
            if "foreign" in extra:
                out.mkdir()
                (out / "keep.txt").write_text("x", encoding="utf-8")
            code = subprocess.run([sys.executable, str(TOOLS / "build_site.py"), "--records", str(records), "--story",
                                   str(story), "--out", str(out)] + [e for e in extra if e != "foreign"],
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False).returncode
            report = tmp / "site-build-report" / "MATH-RENDER.json"
            return (code, json.loads(report.read_text()) if report.is_file() else None,
                    (out / "index.html").is_file(), (out / "keep.txt").is_file())

    def test_good_build(self):
        self.assertEqual(self.build(lambda c, f: None)[0], 0)

    def test_katex_error_fails(self):
        code, report, written, _ = self.build(lambda c, f: c.update(statement_tex="\\(\\nosuchmacro\\)"))
        self.assertEqual((code, written), (1, False))
        self.assertEqual(report["error_count"], 1)
        code, _, written, _ = self.build(lambda c, f: c.update(statement_tex="\\(\\nosuchmacro\\)"),
                                         ["--allow-math-errors"])
        self.assertEqual((code, written), (0, True))

    def test_unknown_command_fails(self):
        code, report, _, _ = self.build(lambda c, f: c.update(statement_tex="a \\mystery b"))
        self.assertEqual(code, 1)
        self.assertIn("\\mystery", report["unknown_commands"])

    def test_unresolved_data_ref_fails(self):
        def mutate(card, frags):
            frags["home"] += '<p><span data-ref="prop:none">s</span></p>'
        code, report, _, _ = self.build(mutate, ["--allow-math-errors"])
        self.assertEqual(code, 1)
        self.assertEqual(report["unresolved"][0]["key"], "prop:none")

    def test_foreign_out_refused(self):
        code, _, written, kept = self.build(lambda c, f: None, ["foreign"])
        self.assertEqual((code, written, kept), (2, False, True))


def read(rel):
    return (SITE / rel).read_text(encoding="utf-8")


def atlas_json():
    return json.loads(read("atlas.json"))


def records_dir():
    return Path(os.environ.get("ATLAS_RECORDS", str(TOOLS.parent / "records")))


def recorded_links():
    return json.loads((records_dir() / "links.json").read_text(encoding="utf-8"))["links"]


class RepairTest(unittest.TestCase):
    """One test per repaired defect, on the generated site."""

    def test_relations_come_from_the_links(self):  # 1
        atlas, links = atlas_json(), recorded_links()
        self.assertTrue(links)
        for script in atlas["checks"]:
            self.assertEqual(script["related"], [{k: v for k, v in x.items() if k != "script"}
                                                 for x in links if x["script"] == script["id"]], script["id"])
        self.assertEqual(sum(len(s["related"]) for s in atlas["checks"]), len(links))

    def test_card_scripts_match_checks(self):  # 3
        atlas = atlas_json()
        total = 0
        for card in atlas["results"]:
            related = [(s["id"], s["path"], r["supports"]) for s in atlas["checks"] for r in s["related"]
                       if r["card"] == card["id"]]
            total += len(related)
            self.assertEqual([(x["script"], x["path"], x["supports"]) for x in card["scripts"]], related, card["id"])
            self.assertTrue(all(x["basis"] and x["leaves_open"] and x["kind"] for x in card["scripts"]))
            own = json.loads(read("results/%s/card.json" % card["id"]))
            self.assertEqual(own["scripts"], card["scripts"])
            page = read("results/%s/index.html" % card["id"])
            self.assertEqual(len(re.findall(r"<p>What it covers: ", page)), len(related), card["id"])
        self.assertGreater(total, 0)

    def test_result_descriptions(self):  # 4
        for path in SITE.glob("results/*/index.html"):
            text = path.read_text(encoding="utf-8")
            found = Page(text).descriptions[0]
            self.assertRegex(found, r"^\w+ [\w.]+ of (The Unrestricted Tidal Sky|Scalar-potential obstructions), "
                                    r"p\. \d+(: .+)?\. Statement as printed, with page, citation and status\.$")
            self.assertNotRegex(found, r"\\|beginequation|mathsf|mathcal")
            og = re.search(r'property="og:description" content="([^"]*)"', text).group(1)
            self.assertEqual(html_unescape(og), found)

    def test_llms_full(self):  # 5
        text = read("llms-full.txt")
        for bad in (r"\cite", r"\ref{", r"\eqref", r"\label", r"\begin{equation}", "[skyjets", "(see paper)"):
            self.assertNotIn(bad, text)
        lines = text.split("\n")
        opens = [i for i, x in enumerate(lines) if x == "\\["]
        self.assertTrue(opens)
        for i in opens:
            end = next(j for j in range(i + 1, len(lines)) if lines[j].startswith("\\]"))
            self.assertNotIn("", lines[i + 1:end])
        for match in re.finditer(r"\[(\d[^\]\n]*)\]", text.split("## uts-proposition-1 ")[1].split("\n## ")[0]):
            self.assertRegex(match.group(1), r"^\d+")
        if REAL:
            theorem = text.split("## uts-theorem-4 ")[1].split("\n## ")[0]
            self.assertIn("\\[\n|X|=o(|\\zeta|).\n\\] (9)\n", theorem)
            letter = text.split("## letter-proposition-2 ")[1].split("\n## ")[0]
            self.assertIn("\\] (11)\n(a) Then, in the coordinates of (11)", letter)

    def test_printed_note(self):  # 6
        for path in SITE.glob("results/*/index.html"):
            text = path.read_text(encoding="utf-8")
            after = text.split('<section class="statement"')[1]
            self.assertIn("The statement is reproduced as printed. Words such as \u201cabove\u201d", after, str(path))

    def test_open_parts(self):  # 7
        atlas = atlas_json()
        keys = (("positive_tex", "Positive"), ("obstruction_tex", "Obstruction"), ("open_question_tex", "Open"))
        index = read("open/index.html").split('<ul class="open">')[1]
        llms = read("llms-full.txt").split("# Open questions")[1]
        for o in atlas["open_questions"]:
            want = [label for key, label in keys if o[key]]
            page = read("open/%s/index.html" % o["cell"])
            self.assertEqual([h for h in re.findall(r"<h2>([^<]*)</h2>", page) if h in dict((b, a) for a, b in keys)],
                             want, o["cell"])
            item = index.split('/open/%s/">' % o["cell"])[1].split("</li>")[0]
            self.assertEqual(re.findall(r"<strong>(\w+):</strong>", item), want, o["cell"])
            block = llms.split("## %s " % o["cell"])[1].split("\n## ")[0]
            self.assertEqual(re.findall(r"^(Positive|Obstruction|Open):", block, re.M), want, o["cell"])
            self.assertNotIn("Established", page)

    def test_checks_run_wording(self):  # 8
        text = read("checks/index.html")
        self.assertNotIn("Replayed", text)
        self.assertIn('<th scope="col">Run on 2026-12-30</th>', text)
        self.assertIn("Each script was run once by the maintainer on 2026-12-30 in a clean copy. A run shows that "
                      "the script reproduces its recorded output, nothing more.", text)
        self.assertIn("which also requires a control that fails.", text)
        self.assertEqual(len(re.findall(r"<td>exit 0; output equal (to the deposited record|after removing the "
                                        r"fields [\w., ]+)</td>", text)), 25)
        if REAL:
            self.assertIn("Versions used: Python 3.12.14, SymPy 1.14.0.", text)

    def test_results_heading(self):  # 9
        text = read("results/index.html")
        self.assertIn("<h1>Numbered results</h1><p>%d records: the numbered theorems, propositions, corollaries and "
                      "lemmas of the two papers, and the classification. Remarks are not recorded.</p>"
                      % len(atlas_json()["results"]), text)
        if nobody_replayed():  # otherwise the status filter offers the word
            self.assertNotIn(">Replayed<", text)

    def test_titles(self):  # 10
        for name, page in pages(SITE).items():
            self.assertTrue(page.titles[0].endswith(" \u00b7 Relativity Atlas"), name)
            self.assertGreater(len(page.titles[0]), len(" \u00b7 Relativity Atlas"), name)
            if name.startswith("results/letter-"):
                self.assertNotIn("Tidal Sky", page.titles[0], name)
        self.assertEqual(Page(read("index.html")).titles[0], "The Unrestricted Tidal Sky \u00b7 Relativity Atlas")

    def test_paper_dates(self):  # 11
        both = read("papers/index.html")
        for paper, date in (("uts", "2026-12-06"), ("letter", "2026-12-03")):
            wording = "preprint, published on Zenodo on " + date
            self.assertIn(wording, both)
            self.assertIn(wording, read("papers/%s/index.html" % paper))
        self.assertNotIn("preprint, 2026", both)

    def test_no_build_artefacts(self):  # 12
        names = [p.relative_to(SITE).as_posix() for p in SITE.rglob("*")]
        self.assertEqual([n for n in names if Path(n).name.startswith(".")
                          or Path(n).name in ("MATH-RENDER.json", "story-claims.json")], [])
        for listed in ("sitemap.xml", "llms.txt"):
            self.assertNotRegex(read(listed), r"MATH-RENDER|story-claims|atlas-build")

    def test_sweep(self):
        # "Established" is checked on the open-question pages only (their labels must be the table's own);
        # elsewhere it is an ordinary word.
        words = ("Replayed", "beginequation", "endequation", "\\cite", "skyjets", "No script README",
                 "unpublished manuscript", "URL will be inserted", "submitted to", "noindex")
        if not nobody_replayed():  # a recorded replay puts the word on the pages
            words = words[1:]
        hits = [(p.name, w) for p in SITE.rglob("*") if p.is_file() and p.suffix in TEXT_SUFFIXES
                and p.name != "katex.min.js" for w in words if w in p.read_text(encoding="utf-8")]
        self.assertEqual(hits, [])


def html_unescape(text):
    import html
    return html.unescape(text)


CC_BY = "https://creativecommons.org/licenses/by/4.0/"
STATUSES = ("stated", "checked-as-disclosed")
PDF = {"uts": "https://zenodo.org/records/24866146/files/The-Unrestricted-Tidal-Sky.pdf",
       "letter": "https://zenodo.org/records/24780834/files/Scalar-potential-obstructions.pdf"}


def definitions():
    data = json.loads((TOOLS.parent / "schema/status.json").read_text(encoding="utf-8"))
    return {s["id"]: s["definition"] for s in data["statuses"]}


def disclosures():
    return json.loads((records_dir() / "disclosures.json").read_text(encoding="utf-8"))


def recorded_statuses():
    """records/status.json: what each card carries, so that a decision does not turn these tests red."""
    return json.loads((records_dir() / "status.json").read_text(encoding="utf-8"))["cards"]


def names_of(entry):
    return [e["status"] for e in entry["status"]]


def closing_sentence(entry, noun="result"):
    if entry["history"]:
        return "No other status is in force for this %s." % noun
    return "No other status has been assigned to this %s." % noun


def occurring_statuses():
    """The statuses in force on any result card, in the order of the vocabulary."""
    records = json.loads((records_dir() / "results.json").read_text(encoding="utf-8"))["cards"]
    found = {name for c in records for name in names_of(recorded_statuses()[c["id"]])}
    return [name for name in definitions() if name in found]


def nobody_replayed():
    return "replayed" not in occurring_statuses()


def nodes(value):
    if isinstance(value, dict):
        yield value
        value = list(value.values())
    if isinstance(value, list):
        for item in value:
            for found in nodes(item):
                yield found


class StatusAndLicenceTest(unittest.TestCase):
    def test_both_statuses_with_quote(self):
        wanted, atlas, texts = disclosures(), atlas_json(), definitions()
        self.assertEqual({c["paper"] for c in atlas["results"]}, {"uts", "letter"})
        for card in atlas["results"]:
            cid, found = card["id"], wanted[card["paper"]]
            page = read("results/%s/index.html" % cid)
            block = re.search(r'<section class="status".*?</section>', page, re.S).group(0)
            names = names_of(recorded_statuses()[cid])
            self.assertEqual(names[:2], list(STATUSES), cid)
            self.assertEqual(re.findall(r"<dt><strong>([^<]*)</strong>", block), names, cid)
            for name in names:
                self.assertIn(texts[name], html_unescape(block), cid)
            quotes = re.findall(r'<q class="disclosure">(.*?)</q>', block, re.S)
            self.assertEqual([html_unescape(q) for q in quotes], [found["quote"]], cid)
            self.assertIn('href="%s#page=%d"' % (PDF[card["paper"]], found["pdf_page"]), block, cid)
            own = json.loads(read("results/%s/card.json" % cid))
            for record in (own, card):
                self.assertEqual([e["status"] for e in record["status"]], names, cid)
                self.assertEqual(record["status"][1]["evidence"], found, cid)

    def test_filter_lists_both(self):
        text, recorded = read("results/index.html"), recorded_statuses()
        select = re.search(r'<select data-filter="status">.*?</select>', text, re.S).group(0)
        self.assertTrue(set(STATUSES) <= set(occurring_statuses()))
        self.assertEqual(re.findall(r'<option value="([^"]+)"', select), occurring_statuses())
        items = re.findall(r'<li class="result-item"[^>]* data-status="([^"]*)"><a href="[^"]*/results/([^/"]+)/"', text)
        self.assertTrue(items)
        self.assertEqual(len(items), text.count('class="result-item"'))
        for shown, cid in items:
            self.assertEqual(shown.split(), names_of(recorded[cid]), cid)
            self.assertEqual(shown.split()[:2], list(STATUSES), cid)

    def test_no_other_status_follows_both(self):
        recorded, seen = recorded_statuses(), 0
        for path in SITE.rglob("*.html"):
            text, cid = path.read_text(encoding="utf-8"), path.parent.name
            for at in (m.start() for m in re.finditer("No other status", text)):
                seen += 1
                before = text[text.rfind('<section class="status"', 0, at):at]
                result = path.parent.parent.name == "results"
                for name in STATUSES if result else STATUSES[:1]:
                    self.assertIn("<strong>%s</strong>" % name, before, cid)
                self.assertTrue(text[at:].startswith(closing_sentence(recorded[cid], "result" if result
                                                                      else "record")), cid)
        self.assertGreater(seen, 0)

    def test_llms_status_and_licence(self):
        text, texts = read("llms.txt"), definitions()
        section = text.split("## Status of the results\n\n")[1].split("\n")[0]
        self.assertTrue(set(STATUSES) <= set(occurring_statuses()))
        self.assertEqual(section, " ".join("%s: %s" % (n, texts[n]) for n in occurring_statuses()))
        lines = [x for x in text.splitlines() if "CC BY 4.0" in x]
        self.assertEqual(len(lines), 1)
        for part in (CC_BY, "Code: MIT", "Zenodo records"):
            self.assertIn(part, lines[0])

    def test_atlas_licence(self):
        self.assertEqual(atlas_json()["licence"], {"records_text_figures": "CC-BY-4.0", "code": "MIT",
                                                   "papers": "see their Zenodo records"})

    def test_footer_on_every_page(self):
        for path in SITE.rglob("*.html"):
            footer = re.search(r'<footer class="site">.*?</footer>', path.read_text(encoding="utf-8"), re.S).group(0)
            line = re.search(r'<p class="licence">(.*?)</p>', footer).group(1)
            self.assertEqual(re.sub(r"<[^>]+>", "", line), "Text, records and figures: CC BY 4.0. Code: MIT. The "
                             "papers keep the terms of their Zenodo records.", path.parent.name)
            links = re.findall(r'<a href="([^"]+)">([^<]+)</a>', line)
            self.assertEqual(links[0], (CC_BY, "CC BY 4.0"))
            self.assertEqual(links[1][1], "MIT")
            self.assertTrue(links[1][0].endswith("/blob/main/LICENSE"), links[1][0])

    def test_jsonld_licence(self):
        for name, page in pages(SITE).items():
            found = list(nodes(json.loads(page.jsonld[0])))
            own = [n for n in found if n.get("@type") in ("WebSite", "WebPage")]
            self.assertTrue(own, name)
            self.assertEqual({n.get("license") for n in own}, {CC_BY}, name)
            for n in found:
                if n.get("@type") == "ScholarlyArticle":
                    self.assertFalse({"license", "licence"} & set(n), name)

    def test_no_local_path_in_records(self):
        for folder in (TOOLS.parent / "records", TOOLS.parent / "schema", SITE):
            for path in folder.rglob("*"):
                if path.is_file() and path.suffix in TEXT_SUFFIXES:
                    self.assertNotRegex(path.read_text(encoding="utf-8"), r"/(Users|home)/\w", path.name)

    def test_tools_and_run_records_stay_inside_the_repository(self):
        outside = re.compile(rb"(?<![\w-])wor" rb"k/|/Us" rb"ers/|gate-la" rb"ne")
        for folder in (TOOLS, TOOLS.parent / "records" / "check-runs"):
            files = [p for p in folder.rglob("*") if p.is_file() and "__pycache__" not in p.parts]
            self.assertTrue(files, folder.name)
            for path in files:
                self.assertIsNone(outside.search(path.read_bytes()), path.name)


class RecordHistoryTest(TreeCopy):
    """Disputes, revisions and history on the pages. Each test builds from its own copy of the tree."""

    CARD = "uts-proposition-14"
    ISSUE = "https://example.org/issues/1"

    def built(self):
        r = self.run_tool("build_site.py")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn("0 math errors, 0 unknown commands, 0 unresolved", r.stdout)
        site = self.root / "site"
        for check in (check_links, check_heads, check_sitemap, check_plain):
            self.assertEqual(check(site), [], check.__name__)
        self.assertEqual(check_count(site, self.root / "records"), [])
        folder = self.root / "site/results" / self.CARD
        return ((folder / "index.html").read_text(encoding="utf-8"),
                json.loads((folder / "card.json").read_text(encoding="utf-8")),
                json.loads((self.root / "site/atlas.json").read_text(encoding="utf-8")))

    def test_dispute_then_lift(self):
        self.assertEqual(self.decide(self.CARD, "disputed", "issue_id=" + self.ISSUE).returncode, 0)
        page, card, atlas = self.built()
        banner = page.find("<strong>Disputed.</strong>")
        self.assertTrue(0 <= banner < page.find('<section class="statement"'))
        self.assertIn('<a href="%s">' % self.ISSUE, page[banner:banner + 300])
        self.assertIn("disputed", [e["status"] for e in card["status"]])
        entry = next(c for c in atlas["results"] if c["id"] == self.CARD)
        self.assertEqual((entry["revision"], entry["history"]), (1, []))
        self.assertIn("disputed", [e["status"] for e in entry["status"]])
        self.assertNotIn("History of this record", page)

        r = self.decide(self.CARD, "disputed", action="lift", reason="Answered in the open.")
        self.assertEqual(r.returncode, 0, r.stderr)
        page, card, _ = self.built()
        self.assertNotIn("<strong>Disputed.</strong>", page)
        self.assertNotIn("disputed", [e["status"] for e in card["status"]])
        history = page[page.index("History of this record"):]
        for part in ("disputed", "Answered in the open.", self.ISSUE):
            self.assertIn(part, history)
        self.assertNotIn("No other status has been assigned", page)
        self.assertEqual(card["history"][0]["reason"], "Answered in the open.")

    def test_new_revision(self):
        self.assertEqual(self.decide(self.CARD, "disputed", "issue_id=" + self.ISSUE).returncode, 0)
        path = "records/results.json"
        old = next(c for c in json.loads((self.root / path).read_text(encoding="utf-8"))["cards"]
                   if c["id"] == self.CARD)["statement_tex"]
        self.edit_json(path, lambda d: next(c for c in d["cards"] if c["id"] == self.CARD).update(
            statement_tex="A replacement wording."))
        r = self.run_tool("new_revision.py", self.CARD, "--reason", "The hypothesis was too weak.")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assert_valid()
        page, card, _ = self.built()
        self.assertIn("Revision 2 of this record.", page)
        banner = page.find("<strong>Disputed since revision 1.</strong>")
        self.assertTrue(0 <= banner < page.find('<section class="statement"'))
        dispute = next(e for e in card["status"] if e["status"] == "disputed")
        self.assertEqual(dispute["raised_on_revision"], 1)
        history = page[page.index("History of this record"):]
        for part in ("Wording of revision 1", "The hypothesis was too weak."):
            self.assertIn(part, history)
        self.assertNotIn("<strong>disputed</strong>", history)
        self.assertEqual(card["history"], [])
        self.assertEqual(card["revision"], 2)
        self.assertEqual(card["earlier_revisions"][0]["revision"], 1)
        self.assertEqual(card["earlier_revisions"][0]["statement_tex"][:20], old[:20])

        r = self.decide(self.CARD, "disputed", action="lift", reason="Answered in the open.", revision=1)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assert_valid()
        page, card, _ = self.built()
        self.assertNotIn("<strong>Disputed", page)
        self.assertNotIn("disputed", [e["status"] for e in card["status"]])
        history = page[page.index("History of this record"):]
        for part in ("<strong>disputed</strong> (revision 1)", "Answered in the open."):
            self.assertIn(part, history)

    def test_untouched_records_show_no_history(self):
        for path in SITE.glob("results/*/index.html"):
            text = path.read_text(encoding="utf-8")
            card = json.loads((path.parent / "card.json").read_text(encoding="utf-8"))
            self.assertEqual("History of this record" in text, bool(card["history"]) or card["revision"] > 1,
                             path.parent.name)
            self.assertIn("Revision %d of this record." % card["revision"], text, path.parent.name)


NO_LINK = ("No deposited calculation is tied to this result. The calculations deposited with the paper are listed "
           "under Checks, each with the place in the paper it names.")
NO_LINK_LETTER = ("No deposited calculation of this repository is tied to this result. The Letter's programs are in "
                  "the pack deposited with it (in this repository as papers/letter/reproducibility-pack.zip); its Lean package is "
                  "unpacked under formal/letter.")


def no_link_sentence(cid):
    return NO_LINK_LETTER if cid.startswith("letter-") else NO_LINK
BLOCK = "<h2>Deposited calculations for this result</h2>"


def plain_text(page):
    return html_unescape(re.sub(r"<[^>]+>", "", page))


def check_link_pages(case, site, links):
    """Every result page, script entry and record shows exactly `links`, in both directions."""
    atlas = json.loads((site / "atlas.json").read_text(encoding="utf-8"))
    checks = (site / "checks/index.html").read_text(encoding="utf-8")
    pairs = sorted((x["card"], x["script"]) for x in links)
    case.assertEqual(sorted((c["id"], x["script"]) for c in atlas["results"] for x in c["scripts"]), pairs)
    case.assertEqual(sorted((r["card"], s["id"]) for s in atlas["checks"] for r in s["related"]), pairs)
    on_results, on_checks = [], []
    for card in atlas["results"]:
        cid = card["id"]
        page = (site / "results" / cid / "index.html").read_text(encoding="utf-8")
        own = json.loads((site / "results" / cid / "card.json").read_text(encoding="utf-8"))
        case.assertEqual(own["scripts"], card["scripts"], cid)
        mine = [x for x in links if x["card"] == cid]
        case.assertEqual(BLOCK in page, bool(mine), cid)
        case.assertEqual(no_link_sentence(cid) in plain_text(page), not mine, cid)
        if not mine:
            if not cid.startswith("letter-"):
                case.assertRegex(page, r'listed under <a href="[^"]*/checks/">Checks</a>, each with the place')
            continue
        block = page.split(BLOCK)[1].split("</ul>")[0]
        on_results += [(cid, s) for s in re.findall(r'href="[^"]*/checks/#check-([^"]+)"', block)]
        for x in mine:
            for label, key in (("What it covers", "supports"), ("What it leaves to the paper", "leaves_open"),
                               ("Why it is listed here", "basis")):
                case.assertIn("%s: %s" % (label, x[key]), plain_text(block), cid)
    for sid, row in re.findall(r'<tr class="check-row" id="check-([^"]+)">(.*?)</tr>', checks, re.S):
        mine = [x for x in links if x["script"] == sid]
        on_checks += [(c, sid) for c in re.findall(r'href="[^"]*/results/([^/"]+)/"', row)]
        case.assertEqual("Results this calculation is tied to:" in row, bool(mine), sid)
        for x in mine:
            for key in ("supports", "leaves_open", "basis"):
                case.assertIn(x[key], plain_text(row.split("</details>")[1]), sid)  # not folded away
    case.assertEqual(sorted(on_results), pairs)
    case.assertEqual(sorted(on_checks), pairs)


class DisputeListingTest(TreeCopy):
    """An open objection is marked wherever the statement of a result is listed or exported."""

    CARD = "uts-proposition-14"
    ISSUES = ("https://example.org/issues/1", "https://example.org/issues/2")
    MARK = '<strong class="disputed">disputed</strong>'

    def marked(self):
        """The results that carry the mark in llms-full.txt (with the lines), on /results/ and on /subjects/."""
        r = self.run_tool("build_site.py")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        site = self.root / "site"
        full, found = {}, []
        for section in (site / "llms-full.txt").read_text(encoding="utf-8").split("\n## "):
            lines = section.split("\n")
            marks = [x for x in lines if x.startswith("Status: disputed")]
            if marks:
                self.assertEqual(lines[1:1 + len(marks)], marks, "the lines stand directly under the heading")
                full[lines[0].split(" ")[0]] = marks
        for rel, item in (("results/index.html", r'<li class="result-item"[^>]*>(.*?)</li>'),
                          ("subjects/index.html", r"<li>(.*?)</li>")):
            entries = {}
            for body in re.findall(item, (site / rel).read_text(encoding="utf-8"), re.S):
                link = re.search(r'href="/results/([^/"]+)/"', body)
                if link:
                    entries.setdefault(link.group(1), []).append(self.MARK in body)
            self.assertIn(self.CARD, entries, rel)
            for cid, flags in entries.items():
                self.assertEqual(len(set(flags)), 1, (rel, cid, "every entry of a result is marked alike"))
            found.append(sorted(cid for cid, flags in entries.items() if flags[0]))
        return full, found[0], found[1]

    def test_marked_while_an_objection_is_open(self):
        self.assertEqual(self.marked(), ({}, [], []))
        for issue in self.ISSUES:
            r = self.decide(self.CARD, "disputed", "issue_id=" + issue)
            self.assertEqual(r.returncode, 0, r.stderr)
        lines = ["Status: disputed (an objection is open: %s)" % issue for issue in self.ISSUES]
        self.assertEqual(self.marked(), ({self.CARD: lines}, [self.CARD], [self.CARD]))
        for issue in self.ISSUES:
            r = self.decide(self.CARD, "disputed", "issue_id=" + issue, action="lift", reason="Answered.")
            self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(self.marked(), ({}, [], []))


class LinkSiteTest(unittest.TestCase):
    def test_the_recorded_links_are_on_the_pages(self):
        links = recorded_links()
        self.assertTrue(links)
        check_link_pages(self, SITE, links)

    def test_named_locations_stay(self):
        atlas, text = atlas_json(), read("checks/index.html")
        named = [s for s in atlas["checks"] if s["locations"]]
        self.assertTrue(named)
        self.assertEqual(text.count("Paper locations named: "), len(named))


class LinkTreeTest(TreeCopy):
    """Changed links in a copy of the tree: the pages follow, the statuses do not."""

    def rebuilt(self, change):
        before = (self.root / "records/status.json").read_bytes()
        self.edit_json("records/links.json", change)
        for tool in ("build_checks_index.py", "build_status.py", "build_site.py"):
            r = self.run_tool(tool)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertEqual((self.root / "records/status.json").read_bytes(), before)
        self.assert_valid()
        return json.loads((self.root / "records/links.json").read_text(encoding="utf-8"))["links"]

    def test_no_links(self):
        links = self.rebuilt(lambda d: d["links"].clear())
        self.assertEqual(links, [])
        check_link_pages(self, self.root / "site", links)
        pages_ = list((self.root / "site").glob("results/*/index.html"))
        self.assertTrue(pages_)
        for path in pages_:
            text = path.read_text(encoding="utf-8")
            self.assertIn(no_link_sentence(path.parent.name), plain_text(text), path.parent.name)
            self.assertNotIn(BLOCK, text, path.parent.name)

    def test_one_planted_link(self):
        planted = {"card": "letter-proposition-2", "script": "first-variation-witness", "basis": "Planted basis.",
                   "supports": "Planted cover.", "leaves_open": "Planted rest.", "kind": "worked example"}
        before = len(recorded_links())
        links = self.rebuilt(lambda d: d["links"].append(planted))
        self.assertEqual(len(links), before + 1)
        check_link_pages(self, self.root / "site", links)
        page = (self.root / "site/results/letter-proposition-2/index.html").read_text(encoding="utf-8")
        self.assertIn("Planted cover.", page)


def recorded_routes(records):
    return json.loads((records / "letter-routes.json").read_text(encoding="utf-8"))["results"]


PROGRAMS_BLOCK = "<h2>Programs in the Letter&#x27;s deposit</h2>"
FORMAL_BLOCK = "<h2>Formal proofs of steps (Lean 4)</h2>"
NO_FORMAL = "No step of this result is formalised."


def plain_words(quote):
    """The longest stretch of a quoted TeX sentence that holds no TeX, as the page must print it."""
    return max(re.split(r"\\[A-Za-z]+\*?(?:\{[^}]*\})?|\$[^$]*\$|[~{}\[\]\\]|``|''|--", quote), key=len).strip()


def pack_words(text):
    """A line quoted from one of the pack's Markdown files, as the page shows it: without table bars, list dashes,
    asterisks and backticks (the same rule as plain_markdown in build_site.py)."""
    text = re.sub(r"^\s*[-*]\s+", "", text.strip())
    cells = [c.strip() for c in text.strip("|").split("|")] if text.startswith("|") else [text]
    text = ": ".join(c for c in cells if c)
    return re.sub(r"\s+", " ", text.replace("**", "").replace("`", "")).strip()


def check_route_pages(case, site, routes):
    """Every Letter result page shows exactly the entries of the record, in order; card.json carries them."""
    atlas = {c["id"]: c for c in json.loads((site / "atlas.json").read_text(encoding="utf-8"))["results"]}
    full = (site / "llms-full.txt").read_text(encoding="utf-8")
    bibliography = json.loads((records_dir() / "bibliography.json").read_text(encoding="utf-8"))["entries"]
    numbers = {e["key"]: str(e.get("number")) for e in bibliography if e.get("paper") == "letter"}

    def published(value):
        if isinstance(value, str):
            return texhtml.cites_as_numbers(value, numbers.__getitem__)
        if isinstance(value, list):
            return [published(x) for x in value]
        return {k: published(v) for k, v in value.items()} if isinstance(value, dict) else value

    readme = (TOOLS.parent / "formal/letter/README.md").read_text(encoding="utf-8").split("\n")
    for route in routes:
        cid = route["id"]
        page = (site / "results" / cid / "index.html").read_text(encoding="utf-8")
        own = json.loads((site / "results" / cid / "card.json").read_text(encoding="utf-8"))
        case.assertEqual(own["routes"], published(route), cid)
        case.assertEqual(atlas[cid]["routes"], published(route), cid)
        argument = route.get("formal_steps_of_the_argument")
        steps = (argument["steps"] if argument else []) + route["formal_steps"]
        shown = plain_text(page)
        programs = block_of(page, "letter-programs")
        formal = block_of(page, "letter-formal")
        case.assertEqual(PROGRAMS_BLOCK in page, bool(route["programs"]), cid)
        case.assertEqual(page.count(FORMAL_BLOCK), 1, cid)
        # programs: the entry points of the record, the others counted and left to card.json
        entries = [p["file"] for p in route["programs"]
                   if p["file"].endswith(".sh") or "revision-checks/" in p["file"]]
        case.assertEqual([html_unescape(x) for x in re.findall(r'<li data-program="([^"]*)"', page)], entries, cid)
        rest = len(route["programs"]) - len(entries)
        case.assertEqual("further file" in plain_text(programs), bool(rest), cid)
        if rest:
            case.assertIn("%d further file" % rest, plain_text(programs), cid)
            case.assertIn("/results/%s/card.json" % cid, programs, cid)
        for row in re.findall(r"<li data-program=[^>]*>(.*?)</li>", programs, re.S):
            words = plain_text(re.sub(r"^<p><code>.*?</code></p>", "", row))
            if not words:
                continue
            case.assertTrue(words[:1].isupper() and words.endswith(".") and len(words) <= 200, (cid, words))
            pack = " ".join(c["quote"].strip('#" ') for p in route["programs"] for c in p["computes"])
            case.assertIn(words, " ".join(pack.split()), cid)
        # tying sentences: once per block, and every recorded one is covered
        ties = [(programs, [p["tie"] for p in route["programs"]]), (formal, [s["tie"] for s in steps])]
        for block, rows in ties:
            found = re.findall(r'<p data-sentence="[^"]*">(.*?)</p>', block.split("<p>Not formalised:</p>")[0])
            case.assertEqual(len(found), len(set(found)), cid)
            for x in rows:
                words = pack_words(x["quote"]) if x["source"] == "pack" else plain_words(x["quote"])
                case.assertTrue(any(words in plain_text(f) for f in found), (cid, words))
                if x.get("position"):
                    case.assertIn(x["position"], plain_text(block), cid)
            case.assertEqual(len(found) - (1 if argument and block == formal else 0), len(distinct(rows)), cid)
        after = formal.split("<p>Not formalised:</p>")[1:]
        case.assertEqual(re.findall(r'data-sentence="([^"]*)"', "".join(after)),
                         ["%s:%d" % (x["file"], x["line"]) for x in route["not_formalised"]], cid)
        for x in route["not_formalised"] + ([argument["quote"]] if argument else []):
            words = pack_words(x["quote"]) if x["source"] == "pack" else plain_words(x["quote"])
            case.assertIn(words, plain_text(formal), cid)
        # formal steps: one heading per module with the package's words, the theorems folded away
        folded = "".join(re.findall(r"<details>(.*?)</details>", formal, re.S))
        case.assertEqual(re.findall(r'<li data-declaration="([^"]*)"', folded),
                         [html_unescape(s["declaration"]).replace("'", "&#x27;") for s in steps], cid)
        case.assertEqual(len(re.findall(r'href="[^"]*/blob/main/formal/letter/[^"]*#L\d+"><code>', folded)),
                         len(steps), cid)
        case.assertNotIn("<details open", formal, cid)
        modules = list(dict.fromkeys(".".join(s["declaration"].split(".")[:2]) for s in steps))
        case.assertEqual(re.findall(r'<div data-module="([^"]*)"', formal), modules, cid)
        descriptions = re.findall(r"<span data-module-words>(.*?)</span>", formal)
        case.assertEqual(len(descriptions), len(modules), cid)
        section = full.split("\n## %s " % cid)[1].split("\n## ")[0]
        for module, words in zip(modules, descriptions):
            words = plain_text(words)
            count = sum(s["declaration"].startswith(module + ".") for s in steps)
            case.assertIn("%s: %d theorem" % (module, count), plain_text(formal), cid)
            case.assertIn("statements</a>", formal, cid)
            case.assertIn("formal/letter/%s/Statements.lean" % module.replace(".", "/"), formal, cid)
            bullet = [line for line in readme if line.startswith("- `%s` " % module)]
            case.assertEqual(len(bullet), 1, module)
            case.assertIn(words, bullet[0].replace("`", ""), cid)
            case.assertTrue(words.endswith(".") and words.count("(") == words.count(")"), (module, words))
            line = [x for x in section.split("\n") if x.startswith(module + ": ")]
            case.assertEqual(len(line), 1, (cid, module))
            case.assertEqual(line[0][len(module) + 2:].replace("`", ""), words, cid)
            case.assertLess(section.index(line[0]), section.index("- %s." % module), cid)
        for s in steps:
            case.assertRegex(page, r'href="[^"]*/blob/main/formal/letter/%s#L%d"><code>' % (s["file"], s["line"]))
            case.assertIn("Axioms: %s." % (", ".join(s["axioms"]) or "none"), shown, cid)
        case.assertEqual(NO_FORMAL in shown, not steps, cid)
        case.assertEqual("Not formalised:" in shown, bool(route["not_formalised"]), cid)
        if argument:
            case.assertLess(shown.index(argument["note"]), shown.index(steps[0]["declaration"]), cid)
        for word in ("proves the result", "formally checked"):
            case.assertNotIn(word, shown.lower(), cid)
        case.assertEqual([x[2:] for x in section.split("\n") if x.startswith("- GSWeyl.")],
                         [s["declaration"] for s in steps], cid)


def block_of(page, name):
    found = re.findall(r'<section class="%s">(.*?)</section>' % name, page, re.S)
    return found[0] if found else ""


def distinct(rows):
    """The quotes of `rows` that no other quote of the same source contains."""
    return {(x["source"], x["quote"]) for x in rows
            if not any(y["source"] == x["source"] and x["quote"] != y["quote"] and x["quote"] in y["quote"]
                       for y in rows)}


class RouteSiteTest(unittest.TestCase):
    def test_the_recorded_routes_are_on_the_letter_pages(self):
        routes = recorded_routes(records_dir())
        letter = [c["id"] for c in atlas_json()["results"] if c["paper"] == "letter"]
        self.assertEqual(len(letter), 5)
        self.assertEqual(sorted(r["id"] for r in routes), sorted(letter))
        self.assertTrue(any(r["programs"] for r in routes))
        self.assertTrue(any(r["formal_steps"] for r in routes))
        self.assertTrue(any(r.get("formal_steps_of_the_argument") for r in routes))
        check_route_pages(self, SITE, routes)

    def test_tidal_sky_pages_show_neither_block(self):
        others = [c["id"] for c in atlas_json()["results"] if c["paper"] == "uts"]
        self.assertTrue(others)
        for cid in others:
            page = read("results/%s/index.html" % cid)
            self.assertNotIn(PROGRAMS_BLOCK, page, cid)
            self.assertNotIn(FORMAL_BLOCK, page, cid)
            self.assertNotIn("routes", json.loads(read("results/%s/card.json" % cid)), cid)


class RouteTreeTest(TreeCopy):
    """A changed record in a copy of the tree."""

    def test_missing_formal_file_is_rejected(self):
        self.assert_valid()
        self.edit_json("records/letter-routes.json",
                       lambda d: d["results"][0]["formal_steps"][0].update(file="GSWeyl/LT13/Planted.lean"))
        self.assert_rejected("no file formal/letter/GSWeyl/LT13/Planted.lean")

    def test_wrong_line_is_rejected(self):
        self.edit_json("records/letter-routes.json",
                       lambda d: d["results"][0]["formal_steps"][0].update(line=1))
        self.assert_rejected("line 1 does not declare")

    def test_a_result_with_no_formal_step_and_no_entry(self):
        def change(data):
            data["results"][0].update(formal_steps=[])
        self.edit_json("records/letter-routes.json", change)
        r = self.run_tool("build_site.py")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        check_route_pages(self, self.root / "site", recorded_routes(self.root / "records"))


NONE_ADMITTED = "No contributed record has been admitted yet."
BEARING = "Contributed records that bear on this"


def site_texts(site):
    found = {p.relative_to(site).as_posix(): p.read_text(encoding="utf-8") for p in sorted(site.rglob("*"))
             if p.is_file() and p.suffix in TEXT_SUFFIXES and p.name != "katex.min.js"}
    assert found
    return found


class RegisterSiteTest(unittest.TestCase):
    def test_register_of_the_present_records(self):
        cards = json.loads((records_dir() / "results.json").read_text(encoding="utf-8"))["cards"]
        revisions = json.loads((records_dir() / "revisions.json").read_text(encoding="utf-8"))["cards"]
        admitted = sorted(set(revisions) - {c["id"] for c in cards})
        page = read("contributions/index.html")
        self.assertEqual([c["id"] for c in atlas_json()["contributions"]], admitted)
        self.assertEqual(NONE_ADMITTED in page, not admitted)
        self.assertIn("pull requests in the repository</a>", page)
        for cid in admitted:
            self.assertIn("/contributions/%s/" % cid, page)
        for name in ("sitemap.xml", "llms.txt", "llms-full.txt"):
            self.assertIn(base_of(SITE) + "/contributions/", read(name), name)
        for name, found in pages(SITE).items():
            self.assertTrue(any(x.endswith("/contributions/") for x in found.links), name)


class RegisterTreeTest(TreeCopy):
    """Proposals and admitted records, in a copy of the tree."""

    CID = "proposed-demo-record"
    HOSTILE = "<script>alert(1)</script>"

    def setUp(self):
        TreeCopy.setUp(self)
        results = json.loads((self.root / "records/results.json").read_text(encoding="utf-8"))["cards"]
        known = {c["id"] for c in results}
        # start from an empty register, whatever has been admitted in the tree itself
        self.edit_json("records/revisions.json",
                       lambda d: d.update(cards={k: v for k, v in d["cards"].items() if k in known}))
        self.assertEqual(self.run_tool("build_status.py").returncode, 0)
        self.card = "contributions/%s/card.json" % self.CID
        shutil.copytree(self.root / "contributions/EXAMPLE-reconstruction", self.root / "contributions" / self.CID)
        self.edit_json(self.card, lambda d: d.update(id=self.CID, title="A demonstration record"))

    def admit(self):
        """Admit the record, or record a new wording of it. Each revision takes a fresh replay record."""
        r = self.run_tool("new_revision.py", self.CID, "--reason", "admitted", "--date", "2026-12-31",
                          "--replay", self.replay_record(self.CID, self.CID))
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assert_valid()

    def built(self):
        r = self.run_tool("build_site.py")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn("0 math errors, 0 unknown commands, 0 unresolved", r.stdout)
        return site_texts(self.root / "site")

    def page(self, texts, rel="contributions/%s/index.html" % CID):
        return texts[rel]

    def test_a_proposal_appears_nowhere(self):
        texts = self.built()
        self.assertEqual([n for n, t in texts.items() if self.CID in t or "A demonstration record" in t], [])
        self.assertIn(NONE_ADMITTED, texts["contributions/index.html"])
        self.assertIn(NONE_ADMITTED, texts["llms.txt"])

    def test_an_admitted_record(self):
        self.edit_json(self.card, lambda d: d.update(
            targets=["uts-theorem-5", "event-exact-determination"],
            sources=[{"citation": "A source.", "doi_or_arxiv": "10.1000/x", "locator": "p. 1", "role": "premise"}]))
        self.admit()
        texts = self.built()
        site = self.root / "site"
        for name in ("contributions/index.html", "contributions/%s/index.html" % self.CID, "atlas.json",
                     "llms-full.txt", "llms.txt", "sitemap.xml"):
            self.assertIn(self.CID, texts[name], name)
        entry = json.loads(texts["atlas.json"])["contributions"]
        self.assertEqual([(e["id"], e["targets"], e["revision"], e["path"]) for e in entry],
                         [(self.CID, ["uts-theorem-5", "event-determination"], 1, "contributions/" + self.CID)])
        self.assertEqual([s["status"] for s in entry[0]["status"]], ["stated"])
        page = self.page(texts)
        for part in ("A demonstration record", "Hypotheses", "What is held fixed", "Limits", "What would refute it",
                     "A source. (role: premise). DOI or arXiv: 10.1000/x. Place: p. 1", "AI tools were used: Claude.",
                     "Example card of the repository.", "<strong>stated</strong>", "Revision 1 of this record.",
                     "No other status has been assigned to this record.", "/tree/main/contributions/" + self.CID,
                     "result_id=" + self.CID, "Report a problem with this record", 'class="katex"',
                     'href="/results/uts-theorem-5/"', 'href="/open/event-determination/"'):
            self.assertIn(part, page)
        for rel in ("results/uts-theorem-5/index.html", "open/event-determination/index.html", "open/index.html"):
            self.assertIn(BEARING, texts[rel], rel)
            self.assertIn('href="/contributions/%s/"' % self.CID, texts[rel], rel)
        self.assertNotIn(BEARING, texts["results/uts-theorem-4/index.html"])
        self.assertEqual([n for n, t in texts.items() if "proposed-example-reconstruction" in t], [])
        for check in (check_links, check_heads, check_sitemap, check_external):
            self.assertEqual(check(site), [], check.__name__)

    def test_contributor_text_is_escaped(self):
        hostile = self.HOSTILE
        self.edit_json(self.card, lambda d: (
            d.update(title="Title " + hostile, statement="Text " + hostile + " and $a<b$ \x00M0\x00 end.",
                     hypotheses=["H " + hostile], held_fixed=["F " + hostile], limits="L " + hostile,
                     falsifier="W " + hostile, targets=["uts-theorem-5"],
                     sources=[{"citation": hostile, "doi_or_arxiv": "javascript:alert(2)", "role": "context"}],
                     ai_use={"used": True, "tools": [hostile], "what_for": hostile, "verified_how": hostile}),
            d["contributor"].update(credit_line="C " + hostile)))
        self.admit()
        texts = self.built()
        shown = {n: t for n, t in texts.items() if n.endswith(".html")}
        self.assertEqual([n for n, t in shown.items() if "<script>alert" in t or 'href="javascript' in t], [])
        self.assertIn("&lt;script&gt;alert(1)&lt;/script&gt;", self.page(texts))
        self.assertIn("&lt;script&gt;", texts["results/uts-theorem-5/index.html"])
        self.assertEqual(check_external(self.root / "site"), [])
        self.assertIn("M0 end.", self.page(texts))  # the planted math placeholder stayed text

    def test_new_wording_and_dispute(self):
        self.admit()
        self.edit_json(self.card, lambda d: d.update(statement="A second wording."))
        self.admit()
        self.assertEqual(self.decide(self.CID, "disputed", "issue_id=https://example.org/issues/1").returncode, 0)
        page = self.page(self.built())
        self.assertIn("<strong>Disputed.</strong> An objection to this record is open", page)
        history = page[page.index("History of this record"):]
        for part in ("Wording of revision 1", "exactly two roots", "What is held fixed"):
            self.assertIn(part, history)

    def test_an_example_is_never_listed(self):
        path = self.root / "records/revisions.json"
        entry = json.loads(path.read_text(encoding="utf-8"))["cards"]["uts-theorem-5"]
        self.edit_json("records/revisions.json",
                       lambda d: d["cards"].update({"proposed-example-reconstruction": entry}))
        texts = self.built()
        self.assertEqual([n for n, t in texts.items() if "proposed-example-reconstruction" in t
                          and n != "atlas.json"], [])
        self.assertEqual(json.loads(texts["atlas.json"])["contributions"], [])


class SiteFolderTest(unittest.TestCase):
    def test_default_site_is_built_outside_the_tree(self):
        out = site_under_test.folder({})
        self.assertNotIn(TOOLS.parent, out.parents)
        self.assertTrue((out / "index.html").is_file())


class FixtureRepairs(unittest.TestCase):
    """Behaviour that the present records do not exercise."""

    def test_relation_rule(self):  # 1
        from build_checks_index import relations
        link = {"card": "p22", "script": "demo", "basis": "b", "supports": "s", "leaves_open": "l", "kind": "k"}
        got = relations([link, dict(link, script="other", card="p2")], "demo")
        self.assertEqual(got, [{"card": "p22", "basis": "b", "supports": "s", "leaves_open": "l", "kind": "k"}])
        self.assertEqual(relations([link], "none"), [])

    def build(self, extra=(), related=True):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "records").mkdir()
        (root / "story").mkdir()
        card = {"id": "uts-theorem-1", "paper": "uts", "kind": "theorem", "number": "1", "label": "thm:a",
                "title": None, "pdf_page": 1, "section": {"number": "1", "title": "s"}, "statement_tex": "\\(x\\)",
                "grid": {"domains": [], "questions": []}, "scripts": [{"file": "old.py", "line": "x:"}]}
        script = {"id": "demo", "path": "checks/uts-supplement/Supplemental-Material/demo/demo.py", "summary": "s",
                  "computes": "Checks Theorem 1.", "supports": None, "locations": [], "control_shipped": None,
                  "replay": {"date": "2026-12-30", "exit": 0, "seconds": 1, "output_equal": "yes"},
                  "related": [{"card": "uts-theorem-1", "basis": "Why <b>.", "supports": "Covers.",
                               "leaves_open": "Leaves.", "kind": "k"}] if related else []}
        data = {"results": {"cards": [card]}, "open": {"cells": []}, "method": {"six_steps": []},
                "figures": {"figures": []}, "macros": {"macros": []}, "bibliography": {"entries": []},
                "checks": {"scripts": [script]}}
        for name, value in data.items():
            (root / "records" / (name + ".json")).write_text(json.dumps(value), encoding="utf-8")
        for n in ("home", "method", "contribute", "about", "papers"):
            (root / "story" / (n + ".html")).write_text("<!--\ntitle: %s\ndescription: d %s\n-->\n" % (n, n),
                                                        encoding="utf-8")
        (root / "story" / "pitch.md").write_text(FIXTURE_PITCH, encoding="utf-8")
        command = [sys.executable, str(TOOLS / "build_site.py"), "--records", str(root / "records"), "--story",
                   str(root / "story"), "--out", str(root / "out")] + list(extra)
        self.assertEqual(subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE).returncode, 0)
        return root, command

    def test_related_script_sentence(self):  # 2, 3
        root, _ = self.build()
        page = (root / "out/results/uts-theorem-1/index.html").read_text(encoding="utf-8")
        self.assertRegex(page, r'<h2>Deposited calculations for this result</h2><ul class="linked"><li><p>'
                               r'<a href="/checks/#check-demo"><code>demo/demo\.py</code></a></p>'
                               r'<p>What it covers: Covers\.</p><p>What it leaves to the paper: Leaves\.</p>'
                               r'<p>Why it is listed here: Why &lt;b&gt;\.</p></li></ul>')
        self.assertNotIn("No deposited calculation", page)
        card = json.loads((root / "out/results/uts-theorem-1/card.json").read_text(encoding="utf-8"))
        self.assertEqual([(x["file"], x["basis"]) for x in card["scripts"]],
                         [("Supplemental-Material/demo/demo.py", "Why <b>.")])

    def test_report_directory(self):  # 12
        other = tempfile.TemporaryDirectory()
        self.addCleanup(other.cleanup)
        root, command = self.build(["--report", str(Path(other.name) / "r")])
        self.assertTrue((Path(command[-1]) / "MATH-RENDER.json").is_file())
        self.assertFalse(list((root / "out").rglob(".*")))
        self.assertFalse((root / "out/MATH-RENDER.json").exists())
        self.assertEqual(subprocess.run(command, stdout=subprocess.PIPE).returncode, 0, "rebuild over own output")

    def test_fresh_report_directory(self):
        root, command = self.build()
        fresh = root / "fresh-report"
        command = command + ["--report", str(fresh)]
        self.assertEqual(subprocess.run(command, stdout=subprocess.PIPE).returncode, 0)
        self.assertTrue((fresh / ".atlas-build").is_file())
        # A tree that only resembles a build, or holds hidden entries, is still refused.
        (root / "out/.git").mkdir()
        command[-1] = str(root / "other-report")
        self.assertEqual(subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE).returncode, 2)

    def test_status_note(self):  # 13
        root, _ = self.build(related=False)
        page = "results/uts-theorem-1/index.html"
        self.assertNotIn("status-note", (root / "out" / page).read_text(encoding="utf-8"))
        root, _ = self.build(["--status-note", "Note <x>"], related=False)
        self.assertIn('<p class="muted status-note">Note &lt;x&gt;</p>', (root / "out" / page).read_text(encoding="utf-8"))


# ---- guide, questions page, plain words ------------------------------------

NOTICE = ("This guide simplifies on purpose. A sentence followed by a small mark such as \u201cUTS Prop. 15\u201d "
          "states a result in plain words and leaves out most of its conditions. The conditions are on the result "
          "page that the mark links to and, in each chapter, in the part \u201cWhat exactly is shown\u201d. Where "
          "the guide and the paper differ, the paper holds.")
CAST_HTML = r' Terms are explained in <a href="[^"]*/guide/cast/">the cast of characters</a>\.'
CAST_PLAIN = " Terms are explained in the cast of characters: %s/guide/cast/"
MARK = re.compile(r"\[((?:UTS|Letter) [A-Z][a-z]+\.? [\w.]+)\]")
PLAIN_NOTE = "A simplification. The statement below is the result."
PAGE_COUNT = {"uts": 120, "letter": 8}


def guide_pages(root):
    return {p.relative_to(root).as_posix(): p.read_text(encoding="utf-8")
            for p in sorted((root / "guide").rglob("index.html"))} if (root / "guide").is_dir() else {}


def check_guide(root):
    """Notice, chapter navigation, results list, JSON-LD, resolved links, llms and sitemap."""
    problems, found, base = [], guide_pages(root), base_of(root)
    llms, full = (root / "llms.txt").read_text(encoding="utf-8"), (root / "llms-full.txt").read_text(encoding="utf-8")
    sitemap = (root / "sitemap.xml").read_text(encoding="utf-8")
    listed = re.findall(r'<li><a href="([^"]+)">', found["guide/index.html"].split('<section class="allchapters">')[1]
                        .split("</ol>")[0])
    if len(listed) != len(found) - 1:
        problems.append("index lists %d of %d chapters" % (len(listed), len(found) - 1))
    has_cast = "guide/cast/index.html" in found
    with_faq = dict(found)
    if (root / "faq/index.html").is_file():
        with_faq["faq/index.html"] = (root / "faq/index.html").read_text(encoding="utf-8")
    for name, text in with_faq.items():
        noted = name != "faq/index.html" or '<a class="ref" ' in text
        if text.count(NOTICE) != int(noted):
            problems.append("%s: notice count" % name)
        if len(re.findall(re.escape(NOTICE) + CAST_HTML, text)) != int(noted and has_cast):
            problems.append("%s: cast sentence" % name)
    for name, text in found.items():
        url = base + "/" + name[:-len("index.html")]
        if text.count(NOTICE) != 1:
            problems.append("%s: notice" % name)
        elif not text.index("</h1>") < text.index(NOTICE):
            problems.append("%s: notice above the head" % name)
        for where, store in (("sitemap", "<loc>%s</loc>" % url), ("llms.txt", "](%s)" % url),
                             ("llms-full.txt", "\n%s\n" % url)):
            if store not in {"sitemap": sitemap, "llms.txt": llms, "llms-full.txt": full}[where]:
                problems.append("%s: not in %s" % (name, where))
        nav = re.search(r'<nav class="pager chapters"[^>]*>(.*?)</nav>', text, re.S)
        if not nav or ">All chapters</a>" not in nav.group(1):
            problems.append("%s: chapter navigation" % name)
        else:
            own = url[len(base):]
            want = []
            if name == "guide/index.html":
                want += [("next", listed[0])] if listed else []
            else:
                at = next((i for i, href in enumerate(listed) if href.endswith(own)), None)
                if at is None:
                    problems.append("%s: not listed on the index" % name)
                    continue
                want += [("prev", listed[at - 1])] if at else []
                want += [("next", listed[at + 1])] if at + 1 < len(listed) else []
            if re.findall(r'rel="(prev|next)" href="([^"]+)"', nav.group(1)) != want:
                problems.append("%s: previous/next out of order" % name)
        body = text.split('<div class="guide">')[1].split("</main>")[0]
        refs = [h for h in re.findall(r'<a class="ref" href="([^"]+)"', body)]
        results = re.search(r'<section class="onpage">(.*?)</section>', body, re.S)
        shown = re.findall(r'<a href="([^"]+)">(?:UTS|Letter) \u00b7 \w+ [\w.]+</a>', results.group(1)) if results else []
        if sorted(shown) != sorted(set(refs)):
            problems.append("%s: results list differs from the tagged sentences" % name)
        if re.search(r"\sdata-(page|chapter|paper)=", body) or PLACEHOLDER.search(body):
            problems.append("%s: unfilled link or placeholder" % name)
        graph = json.loads(Page(text).jsonld[0]).get("@graph", [])
        kinds = {n.get("@type"): n for n in graph}
        crumbs, article = kinds.get("BreadcrumbList"), kinds.get("Article")
        if not crumbs or not article:
            problems.append("%s: BreadcrumbList or Article missing" % name)
            continue
        names = [x["name"] for x in crumbs["itemListElement"]]
        if names[:2] != ["Home", "Guide"] or len(names) != (2 if name == "guide/index.html" else 3):
            problems.append("%s: breadcrumb %s" % (name, names))
        author = article.get("author", {})
        if not (article.get("headline") and article.get("description") and author.get("name") == "Oliver Elbracht"
                and author.get("identifier") == "https://orcid.org/0009-0009-3485-6310"
                and article.get("isBasedOn") in ("https://doi.org/10.5281/zenodo.24866146",
                                                 "https://doi.org/10.5281/zenodo.24780834")
                and article.get("license") == CC_BY and article.get("inLanguage") == "en"):
            problems.append("%s: Article fields" % name)
    for path in sorted(root.rglob("*.html")):
        for href in re.findall(r'href="([^"]*\.pdf#page=[^"]*)"', path.read_text(encoding="utf-8")):
            paper = next((k for k, v in PDF.items() if href.startswith(v + "#page=")), None)
            number = href.rsplit("=", 1)[1]
            if paper is None or not number.isdigit() or not 1 <= int(number) <= PAGE_COUNT[paper]:
                problems.append("%s: bad PDF link %s" % (path.relative_to(root), href))
    part = full.split("\n# Guide (plain-language chapters)\n")[-1]
    expected = 1 + int('<a class="ref" ' in with_faq.get("faq/index.html", ""))
    if full.count(NOTICE) != expected or not part.startswith("\n" + NOTICE):
        problems.append("llms-full.txt: notice %d times" % full.count(NOTICE))
    if full.count(CAST_PLAIN % base) != (expected if has_cast else 0):
        problems.append("llms-full.txt: cast sentence")
    if "## Guide (plain-language chapters)" not in llms:
        problems.append("llms.txt: no Guide section")
    return problems


def check_faq(root):
    text = (root / "faq/index.html").read_text(encoding="utf-8")
    graph = json.loads(Page(text).jsonld[0]).get("@graph", [])
    faq = [n for n in graph if n.get("@type") == "FAQPage"]
    if not faq:
        return ["no FAQPage"]
    asked = faq[0]["mainEntity"]
    sections = len(re.findall(r'<section\b[^>]*class="[^"]*\bqa\b', text))
    anchors = re.findall(r'<li><a href="#([^"]+)">', re.search(r'<ul class="qlist">(.*?)</ul>', text, re.S).group(1))
    problems = []
    if not sections == len(asked) == len(anchors):
        problems.append("%d questions on the page, %d listed, %d in JSON-LD" % (sections, len(anchors), len(asked)))
    problems += ["no anchor %s" % a for a in anchors if a not in Page(text).ids]
    problems += ["empty question or answer" for q in asked
                 if q.get("@type") != "Question" or not q.get("name") or not q["acceptedAnswer"].get("text")
                 or "<" in q["acceptedAnswer"]["text"][:1]]
    for name in ("sitemap.xml", "llms.txt"):
        if base_of(root) + "/faq/" not in (root / name).read_text(encoding="utf-8"):
            problems.append("%s: no /faq/" % name)
    return problems


def check_marks(root):
    """The bracketed marks of the plain-text guide and questions are the marks the HTML pages show."""
    full = (root / "llms-full.txt").read_text(encoding="utf-8")
    at = [full.find("\n# %s\n" % h) for h in ("Guide (plain-language chapters)", "Questions and answers")]
    text = full[min([i for i in at if i >= 0], default=len(full)):]
    pages_ = list(guide_pages(root).values())
    if (root / "faq/index.html").is_file():
        pages_.append((root / "faq/index.html").read_text(encoding="utf-8"))
    shown = [m.replace("\u00a0", " ") for p in pages_ for m in re.findall(r'<a class="ref" [^>]*>([^<]+)</a>', p)]
    written = MARK.findall(text)
    if sorted(shown) != sorted(written):
        return ["llms-full.txt has %d marks, the pages %d" % (len(written), len(shown))]
    return []


def check_nav(root):
    """Guide first and Questions last in the main navigation, only when the pages exist."""
    problems = []
    has_guide, has_faq = (root / "guide/index.html").is_file(), (root / "faq/index.html").is_file()
    for path in sorted(root.rglob("*.html")):
        nav = re.search(r'<nav aria-label="Primary">(.*?)</nav>', path.read_text(encoding="utf-8"), re.S).group(1)
        labels = re.findall(r">([^<]+)</a>", nav)
        if (labels[0] == "Guide") != has_guide or ("Guide" in labels) != has_guide:
            problems.append("%s: Guide item %s" % (path.relative_to(root), labels))
        if (labels[-1] == "Questions") != has_faq or ("Questions" in labels) != has_faq:
            problems.append("%s: Questions item %s" % (path.relative_to(root), labels))
    return problems


def check_plain(root, plain=None):
    """The block sits directly above the statement, exactly on the cards that carry `plain`."""
    problems, atlas = [], json.loads((root / "atlas.json").read_text(encoding="utf-8"))
    full = (root / "llms-full.txt").read_text(encoding="utf-8")
    for card in atlas["results"]:
        cid = card["id"]
        page = (root / "results" / cid / "index.html").read_text(encoding="utf-8")
        own = json.loads((root / "results" / cid / "card.json").read_text(encoding="utf-8"))
        has = "plain" in card
        if plain is not None and has != (cid in plain):
            problems.append("%s: plain.json and atlas.json differ" % cid)
        block = re.search(r'<section class="plain".*?</section>\s*<section class="statement"', page, re.S)
        if bool(block) != has or page.count("<h2>In plain words</h2>") != int(has) or (PLAIN_NOTE in page) != has:
            problems.append("%s: plain block" % cid)
        if own.get("plain") != card.get("plain"):
            problems.append("%s: card.json" % cid)
        entry = full.split("\n## %s " % cid)[1].split("\n## ")[0]
        if ("In plain words: %s\n" % card.get("plain") in entry) != has or ("In plain words:" in entry) != has:
            problems.append("%s: llms-full.txt" % cid)
    return problems


BOX_PAIRS = [(fg, bg) for bg in ("panel", "code", "bg") for fg in ("text", "strong", "muted", "link", "accent")]


def box_contrast(css):
    """Every text colour on every background of the guide's boxes and the plain-words block, in the one palette."""
    return [(mode, fg, bg, round(contrast(t[fg], t[bg]), 2))
            for mode, t in (("light", palette(css)),) for fg, bg in BOX_PAIRS]


class GuideSiteTest(unittest.TestCase):
    """On the generated site, whether or not it carries a guide."""

    def test_box_contrast(self):
        rows = box_contrast((SITE / "assets/style.css").read_text(encoding="utf-8"))
        self.assertEqual(len(rows), 15)
        self.assertEqual([r for r in rows if r[3] < 4.5], [])

    def test_guide_pages(self):
        if (SITE / "guide/index.html").is_file():
            self.assertEqual(check_guide(SITE), [])
        else:
            self.assertFalse((SITE / "guide").exists())
            self.assertNotIn("## Guide (plain-language chapters)", read("llms.txt"))
            self.assertNotIn("\n# Guide (plain-language chapters)\n", read("llms-full.txt"))

    def test_marks_in_plain_text(self):
        self.assertEqual(check_marks(SITE), [])

    @unittest.skipUnless(REAL, "counts the site's own story files")
    def test_marks_match_story_spans(self):
        records = Path(os.environ.get("ATLAS_RECORDS", str(TOOLS.parent / "records")))
        cards = json.loads((records / "results.json").read_text(encoding="utf-8"))["cards"]
        known = {c.get(k) for c in cards for k in ("id", "label")}
        story = TOOLS.parent / "story"
        keys = [k for p in sorted(story.glob("guide/*.html")) + [story / "faq.html"]
                for k in re.findall(r'<span\b[^>]*\bdata-ref="([^"]*)"',
                                    re.sub(r"<!--.*?-->", "", p.read_text(encoding="utf-8"), flags=re.S))]
        full = read("llms-full.txt")
        part = full[full.index("\n# Guide (plain-language chapters)\n"):]
        self.assertEqual(len(MARK.findall(part)), len([k for k in keys if k in known]))

    def test_notice_in_llms_full(self):
        if (SITE / "guide/index.html").is_file():
            self.assertIn("\n# Guide (plain-language chapters)\n\n" + NOTICE, read("llms-full.txt"))

    def test_cast_sentence(self):
        pages_ = guide_pages(SITE)
        cast = "guide/cast/index.html" in pages_
        for name, text in pages_.items():
            self.assertEqual(bool(re.search(CAST_HTML, text)), cast, name)

    def test_adds_box_rule(self):
        self.assertRegex((SITE / "assets/style.css").read_text(encoding="utf-8"),
                         r"(?m)^\.guide \.box\.adds\{[^}]*border-left-color:var\(--[a-z-]+\)")

    def test_questions_page(self):
        if (SITE / "faq/index.html").is_file():
            self.assertEqual(check_faq(SITE), [])
        else:
            self.assertNotIn(base_of(SITE) + "/faq/", read("sitemap.xml"))

    def test_navigation(self):
        self.assertEqual(check_nav(SITE), [])

    def test_plain_words(self):
        self.assertEqual(check_plain(SITE), [])


def head(title, order=None, paper="uts"):
    lines = ["title: " + title, "description: About " + title]
    if order is not None:
        lines += ["order: %s" % order, "paper: " + paper, "sections: 1", "pages: 1"]
    return "<!--\n%s\n-->\n" % "\n".join(lines)


def guide_fixture():
    """Story files of a small guide, its plain words and its questions page (test data, not the site's text)."""
    index = (head("The path", 0) + '<div class="guide-head"><p class="kicker">Guide</p><h1>The path</h1></div>\n'
             '<p class="lede">Start with <a data-chapter="01">the first chapter</a>.</p>\n')
    one = (head("What does the sky show?", 1) +
           '<div class="guide-head"><p class="kicker">Chapter 1</p><h1>What does the sky show?</h1></div>\n'
           '<p class="lede">A summary with \\(\\Psi_2\\).</p>\n<p class="where">Where we are.</p>\n'
           '<p><span data-ref="thm:a">Sentence <span>one</span> with \\(a &lt; b\\).</span> '
           '<span data-ref="uts-theorem-1">Again.</span></p>\n'
           '\\[ x = y \\]\n\\(\\frac{{a}}{b}\\)\n{{figure 1}}\n{{grid}}\n{{steps}}\n'
           '<div class="box shown"><h2>What exactly is shown</h2><p><a data-page="120">last page</a> '
           '<a data-page="8" data-paper="letter">the Letter</a></p></div>\n'
           '<div class="box known"><h2>What was known before</h2><blockquote class="paper"><p>q</p></blockquote></div>\n'
           '<div class="box limits"><h2>What this does not say</h2><p>x</p></div>\n'
           '<div class="deeper"><p><a data-page="1">Read it</a></p></div>\n'
           '<p class="next"><a data-chapter="2">Next</a></p>\n<!-- hidden remark -->\n')
    two = (head("The second step", 2, "letter") + '<p><span data-ref="prop:b">A Letter sentence.</span></p>\n')
    links = head("Connections", 9) + '<p>Others: <a data-chapter="1">chapter one</a>.</p>\n'
    faq = (head("Questions and answers") + '<h1>Questions</h1>\n'
           '<section class="qa"><h2>What is it?</h2><p>A <em>guide</em> to \\(\\Psi_0\\).</p>'
           '<p><span data-ref="thm:a">Stated.</span></p></section>\n'
           '<section class="qa" id="refereed"><h2>Has it been refereed?</h2><p>Read the status.</p></section>\n')
    return {"guide/index.html": index, "guide/01-sky.html": one, "guide/02-step.html": two,
            "guide/connections.html": links, "faq.html": faq,
            "plain.json": json.dumps({"uts-theorem-1": {"plain": "It holds for \\(x\\). <Only> then."}})}


def fixture_build(test, changes=None, guide=True, heading=None):
    """Build a small site; changes = {story file: text, or None to delete}. Returns (code, output, out, report)."""
    tmp = tempfile.TemporaryDirectory()
    test.addCleanup(tmp.cleanup)
    root = Path(tmp.name)
    (root / "records").mkdir()
    (root / "story/guide").mkdir(parents=True)
    common = {"title": None, "pdf_page": 1, "section": {"number": "1", "title": "s"}, "statement_tex": "\\(x\\)",
              "grid": {"domains": [], "questions": []}, "scripts": []}
    cards = [dict(common, id="uts-theorem-1", paper="uts", kind="theorem", number="1", label="thm:a"),
             dict(common, id="letter-proposition-2", paper="letter", kind="proposition", number="2", label="prop:b")]
    cards[0]["title"] = heading  # the paper's own heading of the first card
    data = {"results": {"cards": cards}, "open": {"cells": []}, "method": {"six_steps": ["First."]},
            "figures": {"figures": [{"number": 1, "caption_tex": "A caption", "pdf_page": 2}]},
            "macros": {"macros": []}, "bibliography": {"entries": []}}
    for name, value in data.items():
        (root / "records" / (name + ".json")).write_text(json.dumps(value), encoding="utf-8")
    files = {n + ".html": "<!--\ntitle: %s\ndescription: d %s\n-->\n<h1>%s</h1>\n" % (n, n, n)
             for n in ("home", "method", "contribute", "about", "papers")}
    files["home.html"] += "<p>{{guide_teaser}}</p>\n"
    files["pitch.md"] = FIXTURE_PITCH
    if guide:
        files.update(guide_fixture())
    files.update(changes or {})
    for name, value in files.items():
        if value is not None:
            (root / "story" / name).write_text(value, encoding="utf-8")
    run = subprocess.run([sys.executable, str(TOOLS / "build_site.py"), "--records", str(root / "records"), "--story",
                          str(root / "story"), "--out", str(root / "out"), "--date", "2026-12-31"],
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    report = root / "site-build-report"
    return run.returncode, (run.stdout + run.stderr).decode("utf-8"), root / "out", report


class GuideFixtureTest(unittest.TestCase):
    def built(self, **kw):
        code, output, out, report = fixture_build(self, **kw)
        self.assertEqual(code, 0, output)
        return out, report

    def test_with_guide(self):
        out, report = self.built()
        for check in (check_guide, check_faq, check_marks, check_nav, check_links, check_heads, check_sitemap,
                      check_external):
            self.assertEqual(check(out), [], check.__name__)
        self.assertEqual(check_words(out, True), [])
        self.assertEqual(check_plain(out, {"uts-theorem-1"}), [])
        self.assertEqual(sorted(guide_pages(out)), ["guide/connections/index.html", "guide/index.html",
                                                    "guide/sky/index.html", "guide/step/index.html"])
        sky = (out / "guide/sky/index.html").read_text(encoding="utf-8")
        for piece in ('href="%s#page=120"' % PDF["uts"], 'href="%s#page=8"' % PDF["letter"],
                      'href="%s#page=1"' % PDF["uts"], 'href="/guide/step/"', 'class="box limits"', 'class="katex"'):
            self.assertIn(piece, sky)
        self.assertNotIn("hidden remark", sky)
        self.assertIn('href="/results/letter-proposition-2/">Letter \u00b7 Proposition 2</a>',
                      (out / "guide/step/index.html").read_text(encoding="utf-8"))
        home = (out / "index.html").read_text(encoding="utf-8")
        self.assertEqual(re.findall(r'<li><a href="(/guide/[^"]*)">', home),
                         ["/guide/sky/", "/guide/step/", "/guide/connections/"])
        self.assertIn("About The second step", home)
        full = (out / "llms-full.txt").read_text(encoding="utf-8")
        part = full.split("# Guide (plain-language chapters)")[1]
        self.assertIn("Sentence one with \\(a < b\\).", part)
        self.assertIn("\\[\nx = y\n\\]", part)
        self.assertNotRegex(part, r"<span|<div|hidden remark")
        self.assertIsNone(PLACEHOLDER.search(part))
        self.assertGreater(full.index("# Guide (plain-language"), full.index("# The six steps"))
        claims = json.loads((report / "story-claims.json").read_text(encoding="utf-8"))
        self.assertEqual({c["source"] for c in claims}, {"guide", "faq", "plain"})
        self.assertEqual(len(claims), 5)
        self.assertIn("Sentence one with \\(a < b\\).", [c["sentence"] for c in claims])

    def test_cast_page(self):
        cast = head("The cast", 15) + "<h1>The cast</h1>\n<p>Terms.</p>\n"
        for name in ("guide/cast.html", "guide/15-cast.html", None):
            out, _ = self.built(changes={name: cast} if name else {})
            self.assertEqual(check_guide(out) + check_faq(out) + check_nav(out) + check_links(out), [], name)
            found = guide_pages(out)
            self.assertEqual("guide/cast/index.html" in found, bool(name))
            for text in list(found.values()) + [(out / "faq/index.html").read_text(encoding="utf-8")]:
                self.assertEqual(bool(re.search(CAST_HTML, text)), bool(name))
            full = (out / "llms-full.txt").read_text(encoding="utf-8")
            self.assertEqual(full.count("Terms are explained in the cast of characters: "), 2 if name else 0)

    def test_marks_follow_the_sentence(self):
        fixture = guide_fixture()
        extra = ('<p><span data-ref="thm:a">No stop yet</span> (see p. 6, <a data-page="6">p. 6</a>). After.</p>\n'
                 '<table><tr><td><span data-ref="prop:b">A cell</span></td><td>Next.</td></tr></table>\n')
        out, _ = self.built(changes={"guide/01-sky.html": fixture["guide/01-sky.html"] + extra})
        full = (out / "llms-full.txt").read_text(encoding="utf-8")
        self.assertIn("Sentence one with \\(a < b\\). [UTS Thm. 1]", full)
        self.assertIn("No stop yet (see p. 6, p. 6). [UTS Thm. 1] After.", full)
        self.assertIn("A cell [Letter Prop. 2]", full)
        self.assertIn("Stated. [UTS Thm. 1]", full.split("\n# Questions and answers\n")[1])
        self.assertIn("Stated. [UTS Thm. 1]", (out / "faq/index.html").read_text(encoding="utf-8"))
        self.assertEqual(check_marks(out), [])

    def test_without_guide(self):
        out, _ = self.built(guide=False)
        for check in (check_nav, check_links, check_heads, check_sitemap, check_external):
            self.assertEqual(check(out), [], check.__name__)
        self.assertEqual(check_words(out, True), [])
        self.assertEqual(check_plain(out, set()), [])
        self.assertFalse((out / "guide").exists())
        self.assertFalse((out / "faq").exists())
        for name in ("index.html", "llms.txt", "llms-full.txt", "sitemap.xml"):
            text = (out / name).read_text(encoding="utf-8")
            self.assertNotRegex(text, r"/guide/|/faq/|guide_teaser|chapterlist", name)

    def test_each_input_is_optional(self):
        only_guide = {"faq.html": None, "plain.json": None}
        out, _ = self.built(changes=only_guide)
        self.assertEqual(check_guide(out) + check_nav(out) + check_links(out), [])
        only_faq = {n: None for n in guide_fixture() if n.startswith("guide/")}
        only_faq["home.html"] = "<!--\ntitle: home\ndescription: d\n-->\n<h1>home</h1>\n"
        out, _ = self.built(changes=only_faq)
        self.assertEqual(check_faq(out) + check_nav(out) + check_links(out), [])

    def test_teaser_only_at_placeholder(self):
        out, _ = self.built(changes={"home.html": "<!--\ntitle: home\ndescription: d\n-->\n<h1>home</h1>\n"})
        self.assertNotIn("chapterlist", (out / "index.html").read_text(encoding="utf-8"))

    def test_checks_see_the_new_pages(self):
        """Controls: a forbidden word, an external load and a broken page are reported on guide and FAQ pages."""
        fixture = guide_fixture()
        out, _ = self.built(changes={"guide/01-sky.html": fixture["guide/01-sky.html"] + "<p>a private note</p>",
                                     "faq.html": fixture["faq.html"] + '<img src="https://example.org/a.png" alt="">'})
        self.assertIn("guide/sky/index.html: contains 'private'", check_words(out, True))
        self.assertIn("faq/index.html loads https://example.org/a.png", check_external(out))
        page = out / "guide/sky/index.html"
        page.write_text(page.read_text(encoding="utf-8").replace(NOTICE, ""), encoding="utf-8")
        self.assertIn("guide/sky/index.html: notice", check_guide(out))

    def fails(self, changes, *reasons):
        code, output, out, _ = fixture_build(self, changes=changes)
        self.assertNotEqual(code, 0, output)
        self.assertFalse((out / "index.html").exists())
        for reason in reasons:
            self.assertIn(reason, output)

    def chapter(self, extra):
        return {"guide/01-sky.html": guide_fixture()["guide/01-sky.html"] + extra}

    def test_fail_unresolved_data_ref(self):
        self.fails(self.chapter('<span data-ref="prop:none">s</span>'), "unresolved data-ref prop:none")
        self.fails(self.chapter('<p data-ref="thm:a">s</p>'), "not on a span")
        self.fails({"faq.html": guide_fixture()["faq.html"] + '<span data-ref="prop:no">s</span>'},
                   "unresolved data-ref prop:no")

    def test_fail_unknown_figure(self):
        self.fails(self.chapter("{{figure 99}}"), "unresolved figure 99")

    def test_fail_unresolved_chapter(self):
        self.fails(self.chapter('<a data-chapter="07">x</a>'), "unresolved data-chapter 07")
        self.fails(self.chapter('<a data-chapter="two">x</a>'), "unresolved data-chapter two")

    def test_fail_data_page(self):
        for attrs in ('data-page="0"', 'data-page="121"', 'data-page="x"', 'data-page="3.5"',
                      'data-page="9" data-paper="letter"', 'data-page="1" data-paper="other"'):
            self.fails(self.chapter("<a %s>x</a>" % attrs), "unresolved data-page")
        self.fails(self.chapter('<p data-page="3">x</p>'), "not a link")

    def test_fail_broken_plain_file(self):
        self.fails({"plain.json": '{"uts-theorem-1": {'}, "plain.json: ")

    def test_fail_plain_key(self):
        self.fails({"plain.json": '{"uts-theorem-9": {"plain": "x"}}'}, "'uts-theorem-9' is not a card id")

    def test_fail_missing_header_lines(self):
        for key in ("title", "description", "order"):
            text = re.sub(r"(?m)^%s:.*\n" % key, "", guide_fixture()["guide/02-step.html"], count=1)
            self.fails({"guide/02-step.html": text}, "guide/02-step.html has no %s: line" % key)

    def test_fail_duplicate_order(self):
        self.fails({"guide/03-again.html": head("Again", 2) + "<p>x</p>"}, "duplicate order number 2")

    def test_fail_math(self):
        self.fails(self.chapter("\\(\\nosuchmacro\\)"), "math error in story/guide/01-sky.html")
        self.fails(self.chapter("an open \\( delimiter"), "unresolved math-delimiter")
        self.fails({"plain.json": json.dumps({"uts-theorem-1": {"plain": "\\(\\nosuchmacro\\)"}})},
                   "math error in uts-theorem-1")


def recorded_witnesses():
    return json.loads((records_dir() / "witnesses.json").read_text(encoding="utf-8"))["entries"]


def witness_sections(page):
    return dict(re.findall(r'<section class="witness" id="([^"]+)">(.*?)</section>', page, re.S))


def witness_uses(section):
    """{(paper, line): [block, ...]} of one object."""
    out = {}
    for paper, line, block in re.findall(r'<article class="witness-use" data-paper="(\w+)" data-line="(\d+)">(.*?)</article>',
                                         section, re.S):
        out.setdefault((paper, int(line)), []).append(block)
    return out


class WitnessSiteTest(unittest.TestCase):
    def setUp(self):
        self.entries = recorded_witnesses()
        self.page = read("witnesses/index.html")
        self.sections = witness_sections(self.page)

    def test_the_page_lists_the_record(self):
        uses = sum(len(e["uses"]) for e in self.entries)
        self.assertTrue(self.entries and uses)
        self.assertEqual(list(self.sections), [e["id"] for e in self.entries])
        self.assertIn("<p>%d examples, with %d recorded uses across the two papers. " % (len(self.entries), uses),
                      self.page)
        self.assertEqual(sorted(re.findall(r'<li><a href="#(w\d+)">', self.page)), sorted(self.sections))
        for e in self.entries:
            shown = witness_uses(self.sections[e["id"]])
            self.assertEqual({k: len(v) for k, v in shown.items()},
                             dict(collections.Counter((u["paper"], u["line"]) for u in e["uses"])), e["id"])

    def test_plain_lines(self):
        with_line = without = 0
        for e in self.entries:
            shown = witness_uses(self.sections[e["id"]])
            for key in shown:
                wanted = [u.get("in_plain_words") for u in e["uses"] if (u["paper"], u["line"]) == key]
                found = []
                for block in shown[key]:
                    line = re.search(r"<p data-plain>In plain words: (.*?)</p>", block, re.S)
                    found.append(html_unescape(line.group(1)) if line else None)
                    self.assertEqual(block.count("In plain words"), 1 if line else 0, (e["id"], key))
                self.assertEqual(found, wanted, (e["id"], key))
                with_line += sum(1 for x in wanted if x)
                without += sum(1 for x in wanted if not x)
        self.assertTrue(with_line and without)

    def test_blocks_on_result_pages(self):
        wanted = {}
        for e in self.entries:
            for u in e["uses"]:
                for cid in u["results"]:
                    wanted.setdefault(cid, set()).add(e["id"])
        self.assertTrue(wanted)
        found = {}
        for path in SITE.glob("results/*/index.html"):
            block = block_of(path.read_text(encoding="utf-8"), "witnesses-used")
            if block:
                found[path.parent.name] = set(re.findall(r'href="[^"]*/witnesses/#(w\d+)"', block))
        self.assertEqual(found, wanted)

    def test_repository_calculations_link_to_checks(self):
        anchors = Page(read("checks/index.html")).ids
        seen = 0
        for e in self.entries:
            for c in e["calculations"]:
                if c["where"] == "repository":
                    anchor = "check-" + c["path"].rstrip("/").split("/")[-1]
                    self.assertIn('/checks/#%s"' % anchor, self.sections[e["id"]])
                    self.assertIn(anchor, anchors)
                    seen += 1
        self.assertTrue(seen)

    def test_no_raw_tex_is_visible(self):
        main = re.search(r"<main\b.*?</main>", self.page, re.S).group(0)
        main = re.sub(r"<annotation\b.*?</annotation>", "", main, flags=re.S)
        self.assertNotIn("tex-raw", main)
        self.assertNotIn("\\", plain_text(main))

    def test_reachable(self):
        for rel in ("results/index.html", "checks/index.html"):
            self.assertIn('/witnesses/"', re.search(r"<main\b.*?</main>", read(rel), re.S).group(0), rel)
        self.assertIn('/witnesses/"', re.search(r'<footer class="site">.*?</footer>', read("index.html"), re.S).group(0))
        for name in ("llms.txt", "llms-full.txt", "sitemap.xml"):
            self.assertIn("/witnesses/", read(name), name)
        self.assertEqual([(x["id"], x["name"], x["uses"]) for x in atlas_json()["witnesses"]],
                         [(e["id"], e["name"], len(e["uses"])) for e in self.entries])


class WitnessTreeTest(TreeCopy):
    """A changed record, in a copy of the tree."""

    def first(self, change):
        self.edit_json("records/witnesses.json", lambda d: change(d["entries"][0]))

    def test_a_name_is_escaped(self):
        self.first(lambda e: e.update(name="Name <b>bold</b>"))
        r = self.run_tool("build_site.py")
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        texts = site_texts(self.root / "site")
        self.assertEqual([n for n, t in texts.items() if n.endswith(".html") and "<b>bold" in t], [])
        self.assertIn("Name &lt;b&gt;bold&lt;/b&gt;", texts["witnesses/index.html"])

    def test_unknown_result_is_rejected(self):
        self.assert_valid()
        self.first(lambda e: e["uses"][0]["results"].append("uts-theorem-999"))
        self.assert_rejected("'uts-theorem-999' is not an existing result card")

    def test_missing_repository_path_is_rejected(self):
        self.assert_valid()
        self.first(lambda e: e["calculations"].append({"where": "repository", "path": "checks/no-such-folder"}))
        self.assert_rejected("no path checks/no-such-folder in the repository")


def subjects_fixture():
    """Descriptive titles and subjects for the two fixture cards (test data, not the site's text)."""
    return {"subjects": [{"id": "goldberg-sachs", "name": "Goldberg\u2013Sachs theorem",
                          "also": ["shear-free", "B\u00e4ckdahl \"quoted\" & <co>"]},
                         {"id": "peeling", "name": "Peeling \u2014 & decay", "also": []}],
            "results": {"uts-theorem-1": {"title": "Shear\u2014free rays and the special sky",
                                          "subjects": ["goldberg-sachs", "peeling"]},
                        "letter-proposition-2": {"title": "Potentials & obstructions", "subjects": ["peeling"]}}}


class SubjectsFixtureTest(unittest.TestCase):
    def built(self, data=None, heading="Transition of the rays"):
        changes = {"subjects.json": json.dumps(data)} if data else {}
        code, output, out, _ = fixture_build(self, changes=changes, heading=heading)
        self.assertEqual(code, 0, output)
        return lambda rel: (out / rel).read_text(encoding="utf-8"), out

    def items(self, page):
        found = re.findall(r'(<li class="result-item"[^>]*>)(.*?)</li>', page, re.S)
        return {re.search(r'/results/([^/"]+)/', body).group(1):
                ({k: html_unescape(v) for k, v in re.findall(r'data-([a-z]+)="([^"]*)"', tag)}, body)
                for tag, body in found}

    def test_the_results_list(self):
        page = self.built(subjects_fixture())[0]("results/index.html")
        items = self.items(page)
        tags, body = items["uts-theorem-1"]
        self.assertEqual(tags["subject"], "goldberg-sachs peeling")
        self.assertEqual(tags["text"], "shear-free rays and the special sky uts theorem 1 goldberg-sachs theorem "
                                       "shear-free backdahl \"quoted\" & <co> peeling - & decay")
        self.assertIn('>UTS \u00b7 Theorem 1</a> <span class="title">Shear\u2014free rays and the special sky</span>',
                      body)
        self.assertIn('<span class="muted">Paper\u2019s heading: Transition of the rays</span><br>', body)
        tags, body = items["letter-proposition-2"]
        self.assertEqual(tags["subject"], "peeling")
        self.assertIn("letter proposition 2", tags["text"])
        self.assertNotIn("goldberg", tags["text"])
        self.assertIn('<span class="title">Potentials &amp; obstructions</span>', body)
        self.assertNotIn("heading:", body)
        # the subjects as visible text, in the order of the result's own list, each a link
        self.assertIn('<span class="muted">Subjects: <a href="/subjects/#goldberg-sachs">Goldberg\u2013Sachs theorem</a>; '
                      '<a href="/subjects/#peeling">Peeling \u2014 &amp; decay</a></span><br>', items["uts-theorem-1"][1])
        self.assertIn('<span class="muted">Subjects: <a href="/subjects/#peeling">Peeling \u2014 &amp; decay</a></span><br>',
                      body)
        turned = subjects_fixture()
        turned["results"]["uts-theorem-1"]["subjects"].reverse()
        self.assertRegex(self.items(self.built(turned)[0]("results/index.html"))["uts-theorem-1"][1],
                         r"Subjects: <a [^>]*#peeling\">.*?</a>; <a [^>]*#goldberg-sachs\">")
        form = re.search(r'<form class="filters" hidden>(.*?)</form>', page, re.S).group(1)
        select = re.search(r'<label>Subject <select data-filter="subject">(.*?)</select></label>', form).group(1)
        self.assertEqual(re.findall(r'<option value="([^"]*)">([^<]*)<', select),
                         [("", "All"), ("goldberg-sachs", "Goldberg\u2013Sachs theorem"),
                          ("peeling", "Peeling \u2014 &amp; decay")])
        self.assertIn('<label>Search titles and subjects <input type="search" data-search></label>', form)
        self.assertIn('<p id="shown" role="status"></p>', page)
        self.assertIn('<p>The same results are also listed <a href="/subjects/">by subject</a>. The titles and subjects '
                      'are labels of this site, not of the papers; the paper’s own heading stands beside each title.</p>',
                      page)

    def test_the_subjects_page(self):
        read_out, out = self.built(subjects_fixture())
        page = read_out("subjects/index.html")
        parts = re.findall(r'<h2 id="([^"]+)">([^<]*)</h2><ul class="results">(.*?)</ul>', page, re.S)
        self.assertEqual([(i, re.findall(r'href="/results/([^/"]+)/"', rows)) for i, _, rows in parts],
                         [("goldberg-sachs", ["uts-theorem-1"]),
                          ("peeling", ["uts-theorem-1", "letter-proposition-2"])])
        self.assertIn('>UTS \u00b7 Theorem 1</a> <span class="title">Shear\u2014free rays and the special sky</span> '
                      '<span class="muted">\u00a71, p.\u00a01</span>', parts[0][2])
        for check in (check_links, check_heads, check_sitemap, check_external):
            self.assertEqual(check(out), [], check.__name__)
        self.assertEqual(check_words(out, True), [])
        self.assertIn("/subjects/</loc>", read_out("sitemap.xml"))
        self.assertRegex(read_out("llms.txt"), r"- \[Results by subject\]\(\S+/subjects/\): the numbered results "
                                               r"listed under the subjects they concern\n")

    def test_the_result_page(self):
        read_out = self.built(subjects_fixture())[0]
        page = read_out("results/uts-theorem-1/index.html")
        self.assertRegex(page, r'</h1><p class="lede">Shear\u2014free rays and the special sky</p><p class="muted">'
                               r'Subjects: <a href="/subjects/#goldberg-sachs">Goldberg\u2013Sachs theorem</a>; '
                               r'<a href="/subjects/#peeling">Peeling \u2014 &amp; decay</a></p>')
        head_ = Page(page)
        self.assertEqual(head_.h1, 1)
        self.assertTrue(head_.titles[0].startswith("Theorem 1: Shear\u2014free rays and the special sky \u00b7 UTS"))
        self.assertIn(": Shear\u2014free rays and the special sky. Statement", head_.descriptions[0])

    def test_structured_data_and_previews(self):
        page = self.built(subjects_fixture())[0]("results/uts-theorem-1/index.html")
        graph = json.loads(re.search(r'<script type="application/ld\+json">(.*?)</script>', page, re.S).group(1))
        part = next(node["hasPart"] for node in graph["@graph"] if "hasPart" in node)
        self.assertEqual((part["name"], part["alternateName"], part["keywords"]),
                         ("Shear\u2014free rays and the special sky", "Theorem 1 (Transition of the rays)",
                          ["Goldberg\u2013Sachs theorem", "Peeling \u2014 & decay"]))
        for key in ("og:title", "og:description", "twitter:title", "twitter:description"):
            value = re.search(r'<meta (?:property|name)="%s" content="([^"]*)">' % key, page).group(1)
            self.assertIn("Shear\u2014free rays and the special sky", html_unescape(value), key)
        plain = self.built()[0]("results/uts-theorem-1/index.html")
        graph = json.loads(re.search(r'<script type="application/ld\+json">(.*?)</script>', plain, re.S).group(1))
        part = next(node["hasPart"] for node in graph["@graph"] if "hasPart" in node)
        self.assertEqual(part["name"], "Theorem 1 (Transition of the rays)")
        self.assertFalse({"alternateName", "keywords"} & set(part))

    def test_llms_txt_lists_the_results_by_subject(self):
        text = self.built(subjects_fixture())[0]("llms.txt")
        section = re.search(r"\n## Pages\n\n(?:- .*\n)+\n## Results by subject\n\n((?:- .*\n)+)\n## ", text)
        self.assertTrue(section, text)
        first, second = section.group(1).splitlines()
        self.assertRegex(first, r"^- Goldberg\u2013Sachs theorem: \[UTS Theorem 1\]\(\S+/results/uts-theorem-1/\)$")
        self.assertRegex(second, r"^- Peeling \u2014 & decay: \[UTS Theorem 1\]\(\S+/results/uts-theorem-1/\), "
                                 r"\[Letter Proposition 2\]\(\S+/results/letter-proposition-2/\)$")

    def test_a_title_of_120_characters_is_accepted(self):
        data = subjects_fixture()
        title = ("word " * 24)[:119] + "z"
        self.assertEqual(len(title), 120)
        data["results"]["uts-theorem-1"]["title"] = title
        read_out, out = self.built(data)
        self.assertIn(title, read_out("results/index.html"))
        page = read_out("results/uts-theorem-1/index.html")
        # nothing cuts it from the title or the descriptions
        for key in ("description", "og:title", "og:description", "twitter:title", "twitter:description"):
            value = re.search(r'<meta (?:property|name)="%s" content="([^"]*)">' % key, page).group(1)
            self.assertIn(title, value, key)
        self.assertIn(title, Page(page).titles[0])
        self.assertEqual(check_heads(out), [])

    def test_machine_files(self):
        data = subjects_fixture()
        read_out = self.built(data)[0]
        atlas = json.loads(read_out("atlas.json"))
        names = {s["id"]: s["name"] for s in data["subjects"]}
        self.assertEqual(atlas["subjects"], [dict(s, results=[c["id"] for c in atlas["results"] if s["id"] in
                                                              data["results"][c["id"]]["subjects"]])
                                             for s in data["subjects"]])
        full = read_out("llms-full.txt")
        for card in atlas["results"]:
            entry = data["results"][card["id"]]
            wanted = [names[i] for i in entry["subjects"]]
            self.assertEqual((card["descriptive_title"], card["subjects"]), (entry["title"], wanted))
            own = json.loads(read_out("results/%s/card.json" % card["id"]))
            self.assertEqual(own["site"], {"descriptive_title": entry["title"], "subjects": wanted})
            self.assertNotIn("descriptive_title", own)
            self.assertRegex(full, r"(?m)^## %s .*\nTitle: %s\nSubjects: %s\nPage 1, " % (
                card["id"], re.escape(entry["title"]), re.escape("; ".join(wanted))))

    def test_without_the_file_nothing_is_added(self):
        read_out, out = self.built()
        self.assertFalse((out / "subjects").exists())
        page = read_out("results/index.html")
        self.assertNotRegex(page, r"data-subject|data-text|data-search|data-filter=\"subject\"|heading:|/subjects/")
        self.assertIn('<span class="title">Transition of the rays</span> <span class="muted">', page)
        page = read_out("results/uts-theorem-1/index.html")
        self.assertNotRegex(page, r"Subjects:|/subjects/|class=\"lede\"")
        self.assertIn("Theorem 1: Transition of the rays \u00b7 UTS", Page(page).titles[0])
        atlas = json.loads(read_out("atlas.json"))
        self.assertNotIn("subjects", atlas)
        for card in atlas["results"]:
            self.assertFalse({"subjects", "descriptive_title"} & set(card))
            self.assertNotIn("site", json.loads(read_out("results/%s/card.json" % card["id"])))
        self.assertNotRegex(read_out("llms-full.txt"), r"(?m)^(Title|Subjects): ")
        for name in ("llms.txt", "sitemap.xml"):
            self.assertNotIn("/subjects/", read_out(name))
        self.assertNotIn("Results by subject", read_out("llms.txt"))

    def fails(self, data, *messages):
        text = data if isinstance(data, str) else json.dumps(data)
        code, output, out, _ = fixture_build(self, changes={"subjects.json": text}, guide=False)
        self.assertEqual(code, 2, output)
        self.assertNotIn("Traceback", output)
        self.assertFalse(out.exists())
        for message in ("BuildError: subjects.json",) + messages:
            self.assertIn(message, output)

    def test_fail_file_shape(self):
        self.fails('{"subjects": [', "subjects.json: ")
        for data in ([], {"subjects": {}, "results": {}}, {"subjects": [], "results": []}):
            self.fails(data, 'subjects.json is not an object with a "subjects" list and a "results" object')

    def test_fail_each_rule(self):
        def entry(data):
            return data["results"]["uts-theorem-1"]

        def subject(data):
            return data["subjects"][0]

        cases = [
            (lambda d: d["results"].pop("uts-theorem-1"), "result 'uts-theorem-1' has no entry"),
            (lambda d: d["results"].update({"uts-theorem-9": entry(d)}), "'uts-theorem-9' is not a card id"),
            (lambda d: d["results"].update({"uts-theorem-1": "x"}), "result 'uts-theorem-1': the entry is not an object"),
            (lambda d: entry(d).update(basis="p. 3"), "result 'uts-theorem-1': unknown key 'basis'"),
            (lambda d: entry(d).update(title="  "), "result 'uts-theorem-1' has no title"),
            (lambda d: entry(d).update(title=7), "result 'uts-theorem-1' has no title"),
            (lambda d: entry(d).update(title="x" * 121),
             "result 'uts-theorem-1': the title has 121 characters, at most 120"),
            (lambda d: entry(d).update(subjects=[]), "result 'uts-theorem-1' needs a list of 1 to 5 subjects"),
            (lambda d: entry(d).update(subjects="peeling"), "result 'uts-theorem-1' needs a list of 1 to 5 subjects"),
            (lambda d: entry(d).update(subjects=["peeling"] * 6),
             "result 'uts-theorem-1' needs a list of 1 to 5 subjects"),
            (lambda d: entry(d).update(subjects=["goldberg-sachs", "nowhere"]),
             "result 'uts-theorem-1': unknown subject 'nowhere'"),
            (lambda d: entry(d).update(subjects=[["peeling"]]), "result 'uts-theorem-1': unknown subject ['peeling']"),
            (lambda d: entry(d).update(subjects=["goldberg-sachs", "goldberg-sachs"]),
             "result 'uts-theorem-1' names a subject twice"),
            (lambda d: d["subjects"].append("x"), "subject 3 is not an object"),
            (lambda d: d["subjects"].append({"id": "Not A Slug", "name": "n", "also": []}),
             "subject 3: id 'Not A Slug' is not a lower-case slug"),
            (lambda d: d["subjects"].append(dict(subject(d))), "subject id 'goldberg-sachs' is used twice"),
            (lambda d: d["subjects"].append({"id": "unused", "name": "n", "also": []}),
             "subject 'unused' is used by no result"),
            (lambda d: subject(d).update(name=""), "subject 'goldberg-sachs' has no name"),
            (lambda d: subject(d).update(also="x"), "subject 'goldberg-sachs': \"also\" is not a list of strings"),
            (lambda d: subject(d).pop("also"), "subject 'goldberg-sachs': \"also\" is not a list of strings"),
        ] + [(lambda d, bad=bad: entry(d).update(title="a %s b" % bad),
              "result 'uts-theorem-1': the title is not plain text (no $, backslash, < or >)")
             for bad in ("$", "\\", "<", ">")]
        for change, message in cases:
            with self.subTest(message=message):
                data = subjects_fixture()
                change(data)
                self.fails(data, message)

    def test_every_problem_is_named(self):
        data = subjects_fixture()
        data["results"]["uts-theorem-1"]["title"] = ""
        data["results"]["letter-proposition-2"]["doubt"] = "?"
        self.fails(data, "result 'uts-theorem-1' has no title", "result 'letter-proposition-2': unknown key 'doubt'")


class SubjectsSiteTest(unittest.TestCase):
    def test_pack_quotations_are_marked_as_excerpts(self):
        seen = 0
        for path in SITE.glob("results/*/index.html"):
            text = path.read_text(encoding="utf-8")
            for found in re.finditer(r"From the pack, [^<]*?, line \d+", text):
                seen += 1
                self.assertTrue(text[found.end():].startswith(" (excerpt, markup removed)"), path.parent.name)
        self.assertTrue(seen)

    def test_search_script(self):
        script = (SITE / "assets/site.js").read_text(encoding="utf-8")
        for piece in ("input[data-search]", "getAttribute('data-text')", r"replace(/[\u2013\u2014]/g, '-')",
                      r"normalize('NFD').replace(/\p{M}/gu, '')", "addEventListener('input', apply)",
                      " of ' + items.length + ' shown'"):
            self.assertIn(piece, script)
        self.assertNotRegex(script, r"fetch\(|XMLHttpRequest|import |https?:")
        for piece in ("function matchesToken(token, text)", "matchesToken(word, item.getAttribute('data-text')"):
            self.assertIn(piece, script)

    @unittest.skipUnless(shutil.which("node"), "node is not on the PATH: the matching function is not run")
    def test_search_forgives_plurals_and_typos(self):
        text = ("shear-free rays uts theorem 4 goldberg-sachs theorem goldberg sachs teukolsky equation killing spinors "
                "schwarzschild spacetime petrov classification gravitational perturbation type d kasner gs theorem")
        found = ["perturbation", "perturbations", "goldberg", "sachs", "goldberg-sachs", "teukolski", "kiling",
                 "spinor", "spinores", "schwarzchild", "petrov", "clasification", "clasifications",
                 "petorv",  # two neighbours swapped, one step
                 "goldberg-sacs", "gravitatoinal", "gravitaional", "4",
                 "gs", "teu", "d", "pet",  # three letters or fewer: the beginning of a word
                 "teuk0"]  # five letters, one step: the shortest that is forgiven
        missed = ["kerr",  # is not "Kasner"
                  "ee", "ys", "hs",  # inside "free", "rays", "sachs", not at the beginning of a word
                  "kerrs", "tpye",
                  "petxxv",  # two steps, six letters
                  "clxssxfi",  # two steps, eight letters: two are allowed from nine
                  "schwxrzschxlx", "sxhwarzschxxd",  # three steps, thirteen letters
                  "electron", "kasnerfield"]
        script = ("const fs = require('fs'), vm = require('vm');"
                  "const page = {querySelector: () => null, querySelectorAll: () => []};"
                  "const context = {document: page, navigator: {}};"
                  "vm.runInNewContext(fs.readFileSync(process.argv[1], 'utf8'), context);"
                  "const [text, words] = JSON.parse(process.argv[2]);"
                  "console.log(JSON.stringify(words.map(w => context.matchesToken(w, text))));")
        run = subprocess.run(["node", "-e", script, str(SITE / "assets/site.js"), json.dumps([text, found + missed])],
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
        self.assertEqual(run.returncode, 0, run.stderr.decode("utf-8"))
        result = dict(zip(found + missed, json.loads(run.stdout)))
        self.assertEqual([w for w in found if not result[w]], [], "must match")
        self.assertEqual([w for w in missed if result[w]], [], "must not match")

    @unittest.skipUnless(REAL and (TOOLS.parent / "story/subjects.json").is_file(), "needs story/subjects.json")
    def test_every_result_has_its_title_and_anchors(self):
        cards = json.loads((records_dir() / "results.json").read_text(encoding="utf-8"))["cards"]
        data = json.loads((TOOLS.parent / "story/subjects.json").read_text(encoding="utf-8"))
        listed = read("results/index.html")
        anchors, seen = Page(read("subjects/index.html")).ids, set()
        for card in cards:
            title = " ".join(data["results"][card["id"]]["title"].split())
            page = read("results/%s/index.html" % card["id"])
            item = re.search(r'<li class="result-item"[^>]*><a href="[^"]*/results/%s/">.*?</li>'
                             % re.escape(card["id"]), listed, re.S).group(0)
            self.assertIn(title, html_unescape(item), card["id"])
            links = re.findall(r'href="[^"]*/subjects/#([^"]+)"', page)
            self.assertTrue(links, card["id"])
            seen |= set(links)
        self.assertTrue(seen <= anchors, sorted(seen - anchors))


def setUpModule():
    global SITE
    SITE = site_under_test.folder()


if __name__ == "__main__":
    unittest.main()
