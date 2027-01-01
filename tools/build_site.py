#!/usr/bin/env python3
"""Static-site generator for the Unrestricted Tidal Sky / Relativity Atlas.

    /usr/bin/python3 tools/build_site.py --records DIR --story DIR --out DIR \\
        --base-url https://relativityatlas.org --date YYYY-MM-DD [--repo-url URL]

Standard library only; node is called to pre-render math with the vendored KaTeX.
Output is deterministic. Nothing is written outside --out and --report (build reports, never part of the site).
Exit codes: 0 ok, 1 gate failed (math, unknown command, unresolved reference), 2 usage.
"""
import argparse
import html
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import unicodedata
import urllib.parse
from pathlib import Path

sys.dont_write_bytecode = True
TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
import gate_validate  # noqa: E402
import guide_text  # noqa: E402
import status_rules  # noqa: E402
import texhtml  # noqa: E402
from atlas_slugs import DOMAINS, QUESTIONS, axis, cell_address, cell_id, slug  # noqa: E402

SITE_NAME = "Relativity Atlas"
FRAMEWORK = "The Unrestricted Tidal Sky"
AUTHOR = "Oliver Elbracht"
ORCID = "https://orcid.org/0009-0009-3485-6310"
MARKER = ".atlas-build"
CC_BY = "https://creativecommons.org/licenses/by/4.0/"
LICENCE = {"records_text_figures": "CC-BY-4.0", "code": "MIT", "papers": "see their Zenodo records"}
DEFAULT_REPO_URL = "https://github.com/relativity-atlas/unrestricted-tidal-sky"
PAPERS = {
    "uts": {"short": "UTS", "record": "24866146", "doi": "10.5281/zenodo.24866146",
            "date": "2026-12-06", "file": "The-Unrestricted-Tidal-Sky.pdf",
            "title": "The Unrestricted Tidal Sky: The Geometry of Becoming Special",
            "name": "The Unrestricted Tidal Sky", "note": "Preprint",
            "brief": "The Unrestricted Tidal Sky", "pages": 120},
    "letter": {"short": "Letter", "record": "24780834", "doi": "10.5281/zenodo.24780834",
               "date": "2026-12-03", "file": "Scalar-potential-obstructions.pdf",
               "title": "Scalar-potential obstructions in Petrov type-I vacuum spacetimes",
               "name": "the Letter", "note": "Preprint with reproducibility pack",
               "brief": "Scalar-potential obstructions", "pages": 8},
}
STORY_PAGES = ["home", "method", "contribute", "about", "papers"]
NAV = [("/method/", "Method"), ("/results/", "Results"), ("/open/", "Open questions"),
       ("/checks/", "Checks"), ("/papers/", "Papers"), ("/contribute/", "Contribute"), ("/about/", "About")]
# The host's visitor statistics are switched on for this site: its script comes from one outside host and
# reports to the site's own address, so that host is allowed for scripts and the site itself for connections.
CSP = ("default-src 'none'; script-src 'self' https://static.cloudflareinsights.com; connect-src 'self'; "
       "style-src 'self'; style-src-attr 'unsafe-inline'; "
       "img-src 'self'; font-src 'self'; base-uri 'none'; form-action 'none'; frame-ancestors 'none'")


GUIDE_NOTICE = ("This guide simplifies on purpose. A sentence followed by a small mark such as \u201cUTS Prop. 15\u201d "
                "states a result in plain words and leaves out most of its conditions. The conditions are on the result "
                "page that the mark links to and, in each chapter, in the part \u201cWhat exactly is shown\u201d. Where "
                "the guide and the paper differ, the paper holds.")
PLAIN_NOTE = "A simplification. The statement below is the result."
LINKED_HEADING = "Deposited calculations for this result"
LINK_LABELS = (("supports", "What it covers"), ("leaves_open", "What it leaves to the paper"),
               ("basis", "Why it is listed here"))
NO_LINK = ("No deposited calculation is tied to this result. The calculations deposited with the paper are listed "
           "under Checks, each with the place in the paper it names.")
NO_LINK_LETTER = ("No deposited calculation of this repository is tied to this result. The Letter's programs are in "
                  "the pack deposited with it (in this repository as papers/letter/reproducibility-pack.zip); its Lean package is "
                  "unpacked under formal/letter.")
PROGRAMS_HEADING = "Programs in the Letter's deposit"
PROGRAMS_LINE = "The Letter's programs are part of the pack deposited with it"
PROGRAMS_ELSEWHERE = "In this repository the pack is kept as one unchanged file, papers/letter/reproducibility-pack.zip."
TIED_BY = {("Letter",): "The Letter ties %s to this result in:",
           ("pack",): "The package ties %s to this result in:",
           ("Letter", "pack"): "The Letter and its pack tie %s to this result in:"}
SENTENCE_END = re.compile(r"[.?!](?=\s|$)")
ABBREVIATION = re.compile(r"\b(?:e\.g|i\.e|cf|vs|Sec|Secs|Eq|Eqs|Ref|Refs)\.$")
FORMAL_HEADING = "Formal proofs of steps (Lean 4)"
NO_FORMAL = "No step of this result is formalised."
NOT_FORMALISED = "Not formalised:"
TIED_RESULTS = "Results this calculation is tied to:"
REGISTER = "Contributed records"
WITNESSES = "Witnesses and counterexamples"
WITNESSES_USED = "Witnesses and counterexamples used here"
WITNESS_LEAD = ("%d examples, with %d recorded uses across the two papers. They are concrete spacetimes, families and "
                "sets of data, used to show that a freedom really occurs, that a stronger statement fails, or that "
                "two fields agree in one thing and differ in another. Each entry below gives the paper\u2019s own sentence for every place the object "
                "is used. Many of them stand in the appendix \u201cResult index, differential comparisons and vacuum "
                "witnesses\u201d of The Unrestricted Tidal Sky.")
WITNESS_GROUPS = ((("uts",), "In The Unrestricted Tidal Sky"), (("letter",), "In the Letter"),
                  (("letter", "uts"), "In both"))
WITNESS_PAPERS = {"uts": "In The Unrestricted Tidal Sky", "letter": "In the Letter"}
NONE_ADMITTED = "No contributed record has been admitted yet."
RECORD_WHAT = ("A contributed record is one exact statement with its hypotheses, a check that anyone can replay and "
               "a control that must fail. The page Contribute says how to send one.")


def plain_markdown(text):
    """A line quoted from a Markdown file, without its markup: table bars, list dashes, asterisks and backticks."""
    text = re.sub(r"^\s*[-*]\s+", "", text.strip())
    cells = [c.strip() for c in text.strip("|").split("|")] if text.startswith("|") else [text]
    text = ": ".join(c for c in cells if c)
    return re.sub(r"\s+", " ", text.replace("**", "").replace("`", "")).strip()
REGISTER_INTRO = "Records from contributors that the maintainer has admitted."
WAITING = "Proposals wait as pull requests in the repository."
BEARING = "Contributed records that bear on this"
NO_TARGET = "No result or open question is named."
ROLES = {"premise": "premise", "credit": "credit", "context": "context"}
# Display math first, then the two inline forms.
FREE_MATH_RX = re.compile(r"\$\$(.+?)\$\$|\\\[(.+?)\\\]|\\\((.+?)\\\)|(?<![\\$])\$([^$\n]+)\$", re.S)
# Control characters and lone surrogates: the former mark math placeholders, the latter cannot be written.
UNPRINTABLE_RX = re.compile("[\x00-\x08\x0b\x0c\x0e-\x1f\x7f\ud800-\udfff]")


class BuildError(Exception):
    pass


PRINTED_NOTE = ("The statement is reproduced as printed. Words such as \u201cabove\u201d, \u201cbelow\u201d and "
                "\u201chere\u201d, and equation, section and reference numbers, refer to the paper.")


def run_text(run):
    """The outcome of one run, from checks.json."""
    if run["exit"] is None:
        return "not recorded"
    equal = run["output_equal"]
    if equal == "yes":
        tail = "output equal to the deposited record"
    elif equal and equal.startswith("yes after "):
        tail = "output equal " + equal[4:]
    elif equal == "no":
        tail = "output not equal to the deposited record"
    else:
        tail = "output not compared"
    return "exit %s; %s" % (run["exit"], tail)


def published(paper):
    return "preprint, published on Zenodo on %s" % PAPERS[paper]["date"]


def esc(s):
    return html.escape(str(s), quote=True)


def pitch_html(text):
    """The opening block as HTML. Its Markdown is only ## headings, paragraphs, - items, ** and *."""
    def inline(s):
        s = html.escape(s, quote=False)
        s = re.sub(r"\*\*(.+?)\*\*", r"<strong>\1</strong>", s)
        return re.sub(r"\*(.+?)\*", r"<em>\1</em>", s)

    out = []
    for block in re.split(r"\n\s*\n", text.strip()):
        lines = block.split("\n")
        if block.startswith("## "):
            out.append("<h2>%s</h2>" % inline(block[3:]))
        elif all(line.startswith("- ") for line in lines):
            out.append("<ul>\n%s\n</ul>" % "\n".join("<li>%s</li>" % inline(line[2:]) for line in lines))
        else:
            out.append("<p>%s</p>" % inline(" ".join(lines)))
    return "<section class=\"pitch\">\n%s\n</section>\n" % "\n".join(out)


def cut(text, limit=158):
    text = text.strip()
    if len(text) <= limit:
        return text
    return text[:limit].rsplit(" ", 1)[0].rstrip(",;:") + "\u2026"


def cleaned(value):
    """Contributor-supplied data without characters that have no place in a text."""
    if isinstance(value, str):
        return UNPRINTABLE_RX.sub("", value)
    if isinstance(value, list):
        return [cleaned(x) for x in value]
    if isinstance(value, dict):
        return {cleaned(k): cleaned(v) for k, v in value.items()}
    return value


def one_line(value):
    return " ".join(str(value).split())


SUBJECT_ID = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
TITLE_LIMIT = 120
SUBJECTS_TITLE = "Results by subject"


def folded(text):
    """Search text: lower case, en and em dashes as hyphens, no combining marks. site.js folds a query the same way."""
    text = unicodedata.normalize("NFD", text.lower().replace("\u2013", "-").replace("\u2014", "-"))
    return one_line("".join(ch for ch in text if not unicodedata.category(ch).startswith("M")))


def png_size(path):
    head = path.read_bytes()[:24]
    return struct.unpack(">II", head[16:24]) if head[:8] == b"\x89PNG\r\n\x1a\n" else (0, 0)


def load_json(directory, name, required=True):
    path = Path(directory) / name
    if not path.is_file():
        if required:
            raise BuildError("missing record file %s" % name)
        return {}
    return json.loads(path.read_text(encoding="utf-8"))


def listing(data, key):
    return data.get(key, []) if isinstance(data, dict) else data


def first_sentence(text):
    """The text through its first sentence end outside brackets and code, or '' if it has none."""
    for end in SENTENCE_END.finditer(text):
        head = text[:end.end()]
        depth = sum(head.count(c) for c in "([{") - sum(head.count(c) for c in ")]}")
        if depth <= 0 and head.count("`") % 2 == 0 and not ABBREVIATION.search(head):
            return head
    return ""


def is_entry_point(path):
    return path.endswith(".sh") or "revision-checks/" in path


def distinct_sentences(rows):
    """Each quoted sentence once; a quote that another quote of the same source contains is not repeated."""
    kept = []
    for row in rows:
        same = [k for k in kept if k["source"] == row["source"]]
        if any(row["quote"] in k["quote"] for k in same):
            continue
        kept = [k for k in kept if not (k in same and k["quote"] in row["quote"])] + [row]
    return kept


TEX_OPENERS = {"\\(": "\\)", "\\[": "\\]", "{": "}"}
TEX_TOKEN = re.compile(r'\\.|[{}"]', re.S)


def close_cut(source):
    """A quoted sentence in the witness record can stop inside math or a group, just before its closing quotation
    mark. The open delimiters are closed there; nothing else is added."""
    out, stack, last = [], [], 0
    for m in TEX_TOKEN.finditer(source):
        token = m.group(0)
        if token in TEX_OPENERS:
            stack.append(TEX_OPENERS[token])
        elif stack and token == stack[-1]:
            stack.pop()
        elif token == '"' and stack and source[m.end():m.end() + 1] in ("", ".", ";"):
            out += [source[last:m.start()]] + stack[::-1]
            last, stack = m.start(), []
    return "".join(out) + source[last:]


def katex_macro(body):
    """KaTeX counts arguments from #1 without a gap: a skipped argument is read and dropped (the Letter's \\pv)."""
    used = {int(d) for d in re.findall(r"#([1-9])", body)}
    return "".join("\\@secondoftwo{#%d}{}" % k for k in range(1, max(used, default=0)) if k not in used) + body


def by_module(steps):
    """The steps grouped by Lean module (GSWeyl.LTnn), in the order of the record."""
    groups = {}
    for s in steps:
        groups.setdefault(".".join(s["declaration"].split(".")[:2]), []).append(s)
    return list(groups.items())


class Site(object):
    def __init__(self, args):
        self.args = args
        self.assets = Path(args.assets).resolve()
        self.story_dir = Path(args.story).resolve()
        self.base = args.base_url.rstrip("/")
        self.prefix = urllib.parse.urlparse(self.base).path.rstrip("/")
        self.repo_url = args.repo_url.rstrip("/")
        self.files = {}          # relative path -> str | bytes | Path
        self.pages = []          # sitemap paths
        self.claims = []
        self.unresolved = []
        self.warnings = []
        self.nav = list(NAV)
        self.guide_index, self.chapters, self.by_order = None, [], {}
        self.faq, self.guide_texts, self.plain = None, [], {}
        self.faq_text = None
        self.subjects, self.titled = [], {}   # from the optional story/subjects.json
        pitch = self.story_dir / "pitch.md"
        if not pitch.is_file():
            raise BuildError("missing story fragment pitch.md")
        self.pitch = pitch.read_text(encoding="utf-8").strip()
        self.load(Path(args.records))

    # ---- records ---------------------------------------------------------
    def load(self, rec):
        self.cards = listing(load_json(rec, "results.json"), "cards")
        ids = [c["id"] for c in self.cards]
        if len(ids) != len(set(ids)):
            raise BuildError("duplicate card ids")
        for c in self.cards:
            if not re.match(r"^[A-Za-z0-9][A-Za-z0-9._-]*$", c["id"]):
                raise BuildError("unsafe card id %r" % c["id"])
            if c["paper"] not in PAPERS:
                raise BuildError("unknown paper in card %s" % c["id"])
        self.open = load_json(rec, "open.json")
        self.method = load_json(rec, "method.json")
        self.figures = {str(f["number"]): f for f in listing(load_json(rec, "figures.json"), "figures")}
        self.bib = listing(load_json(rec, "bibliography.json"), "entries")
        macro_rows = listing(load_json(rec, "macros.json"), "macros")
        refmap = load_json(rec, "refmap.json", required=False)
        self.macros = {p: {} for p in PAPERS}
        for row in macro_rows:
            for paper in ([row["paper"]] if row.get("paper") in PAPERS else PAPERS):
                self.macros[paper][row["name"]] = row["body"]
        self.ctx = {p: None for p in PAPERS}
        shared_math, unknown, problems = [], {}, []
        for paper in PAPERS:
            ctx = texhtml.Ctx(self.macros[paper])
            ctx.math, ctx.unknown, ctx.problems = shared_math, unknown, problems
            self.ctx[paper] = ctx
        self.math, self.unknown, self.problems = shared_math, unknown, problems
        self.math_paper = []
        self.refs = {p: {} for p in PAPERS}
        for paper in PAPERS:
            for label, entry in refmap.get(paper, {}).get("labels", {}).items():
                self.refs[paper][label] = str(entry["number"])
        self.label_card = {p: {} for p in PAPERS}
        for c in self.cards:
            if c.get("label"):
                self.label_card[c["paper"]][c["label"]] = c
                self.refs[c["paper"]][c["label"]] = str(c["number"])
            for label, number in (c.get("ref_numbers") or {}).items():
                self.refs[c["paper"]][label] = str(number)
        self.by_id = {c["id"]: c for c in self.cards}
        self.bib_by_key = {(e.get("paper", "uts"), e["key"]): e for e in self.bib}
        self.table10 = self.cells_of(listing(self.open, "cells"))
        index = load_json(rec, "checks.json", required=False)
        self.checks, self.environment = index.get("scripts", []), index.get("environment")
        self.status = load_json(rec, "status.json", required=False).get("cards", {})
        self.revisions = load_json(rec, "revisions.json", required=False).get("cards", {})
        schema = load_json(TOOLS.parent / "schema", "status.json")["statuses"]
        self.status_definitions = {s["id"]: s["definition"] for s in schema}
        self.related = {}
        for script in self.checks:
            for rel in script["related"]:
                if rel["card"] not in self.by_id:
                    raise BuildError("checks.json relates an unknown card %s" % rel["card"])
                self.related.setdefault(rel["card"], []).append((script, rel))
        table3 = self.open.get("classification_table", {}) if isinstance(self.open, dict) else {}
        self.table3 = self.cells_of(table3.get("cells", []))
        routes = load_json(rec, "letter-routes.json", required=False).get("results", [])
        self.routes = {r["id"]: r for r in routes}
        for cid in self.routes:
            if self.by_id.get(cid, {}).get("paper") != "letter":
                raise BuildError("letter-routes.json names no result of the Letter: %s" % cid)
        self.module_words = self.load_module_words(rec) if self.routes else {}
        self.load_contributions(rec)
        self.load_witnesses(rec)

    def load_witnesses(self, rec):
        """The witness record, and for each result the objects it uses with their first plain line there."""
        self.witnesses = load_json(rec, "witnesses.json", required=False).get("entries", [])
        self.witnesses_at = {}
        seen = set()
        for entry in self.witnesses:
            if not re.match(r"^w[0-9]{2,}$", entry["id"]) or entry["id"] in seen:
                raise BuildError("unsafe or duplicate witness id %r" % entry["id"])
            seen.add(entry["id"])
            here = {}
            for use in self.ordered_uses(entry):
                for cid in use["results"]:
                    if cid not in self.by_id:
                        raise BuildError("witnesses.json names an unknown result %s" % cid)
                    here[cid] = here.get(cid) or use.get("in_plain_words")
            for cid, words in here.items():
                self.witnesses_at.setdefault(cid, []).append((entry, words))

    @staticmethod
    def ordered_uses(entry):
        """The uses grouped by paper, each group in the order of the lines."""
        order = list(PAPERS)
        return sorted(entry["uses"], key=lambda u: (order.index(u["paper"]), u["line"]))

    def load_module_words(self, rec):
        """What each Lean module proves: the first sentence of its bullet in the package's README."""
        readme = Path(rec).resolve().parent / "formal" / "letter" / "README.md"
        if not readme.is_file():
            raise BuildError("the module descriptions need %s" % readme)
        words = {}
        for module, text in re.findall(r"^- `(GSWeyl\.LT\d+)`(?: \([^)\n]*\))?: (.+)$",
                                       readme.read_text(encoding="utf-8"), re.M):
            words[module] = first_sentence(text)
        return words

    def load_contributions(self, rec):
        """Admitted contributions: an id in revisions.json that is no result card. Folders without an entry are
        proposals and appear nowhere; an EXAMPLE- folder is never listed."""
        self.contributions, self.bearing = [], {}
        admitted = sorted(cid for cid in self.revisions if cid not in self.by_id)
        if not admitted:
            return
        folders = status_rules.contribution_folders(rec.resolve().parent)
        targets = {cell_id(d, q): ("open", cell_id(d, q)) for d in DOMAINS for q in QUESTIONS}
        for row in listing(self.open, "cells"):  # the deprecated addresses that the validator still accepts
            targets[gate_validate.legacy_cell_id(row)] = ("open", cell_address(row))
        targets.update({cid: ("results", cid) for cid in self.by_id})
        for cid in admitted:
            folder = folders.get(cid)
            if folder is None:
                raise BuildError("admitted record %r has no contribution folder" % cid)
            if folder.name.startswith("EXAMPLE-"):
                continue
            if not re.match(r"^[A-Za-z0-9][A-Za-z0-9._-]*$", cid):
                raise BuildError("unsafe record id %r" % cid)
            card = cleaned(gate_validate.load_json(folder / "card.json"))
            named = []
            for target in card.get("targets") or []:
                if target not in targets:
                    raise BuildError("record %s names an unknown target %r" % (cid, target))
                if targets[target] not in named:
                    named.append(targets[target])
            entry = {"id": cid, "card": card, "folder": folder.name, "targets": named}
            self.contributions.append(entry)
            for _, target in named:
                self.bearing.setdefault(target, []).append(entry)

    def cells_of(self, rows):
        out = {}
        for row in rows:
            d, q = axis(row["domain"], DOMAINS), axis(row["question"], QUESTIONS)
            if d not in DOMAINS or q not in QUESTIONS:
                raise BuildError("open.json cell outside the grid: %s / %s" % (row["domain"], row["question"]))
            out[cell_id(d, q)] = row
        return out

    def ref_number(self, paper, key, owner):
        entry = self.bib_by_key.get((paper, key))
        if entry is None or not entry.get("number"):
            self.unresolved.append({"where": owner, "kind": "cite", "key": key})
            return key
        return str(entry["number"])

    def public(self, data, paper, owner):
        """A record as published: citation keys inside TeX replaced by printed reference numbers."""
        if isinstance(data, str):
            return texhtml.cites_as_numbers(data, lambda k: self.ref_number(paper, k, owner))
        if isinstance(data, list):
            return [self.public(x, paper, owner) for x in data]
        if isinstance(data, dict):
            return {k: self.public(v, paper, owner) for k, v in data.items()}
        return data

    def readable(self, tex, paper, owner):
        refs = self.refs[paper]
        for label in re.findall(r"\\(?:eq)?ref\{([^}]*)\}", tex):
            if label not in refs:
                self.unresolved.append({"where": owner, "kind": "ref", "key": label})
        return texhtml.llms(tex, refs, lambda k: self.ref_number(paper, k, owner))

    # ---- TeX -------------------------------------------------------------
    def conv(self, owner, paper, named=False):
        def cite(key):
            entry = self.bib_by_key.get((paper, key))
            if entry is None:
                self.unresolved.append({"where": owner, "kind": "cite", "key": key})
                return None, key
            number = str(entry.get("number") or key)
            return (self.url("/papers/%s/" % paper) + "#bib-" + number, number)

        converter = texhtml.Converter(self.ctx[paper], owner, self.refs[paper], cite)
        base_command = converter.command

        def command(s, i, out, depth):
            m = re.compile(r"\\(eqref|ref)\{([^}]*)\}").match(s, i)
            if m:
                label = m.group(2)
                card = self.label_card[paper].get(label)
                if card:
                    text = "%s %s" % (card["kind"].title(), card["number"]) if named else card["number"]
                    out.append("<a href=\"%s\">%s</a>" % (self.url("/results/%s/" % card["id"]), esc(text)))
                    return m.end()
                if label not in self.refs[paper]:
                    self.unresolved.append({"where": owner, "kind": "ref", "key": label})
            return base_command(s, i, out, depth)

        converter.command = command
        return converter

    def tex(self, owner, paper, source, block=False, named=False):
        c = self.conv(owner, paper, named)
        out = c.block(source) if block else c.convert(source)
        self.math_paper.extend([paper] * (len(self.math) - len(self.math_paper)))
        return out

    def render_math(self):
        results = [None] * len(self.math)
        node = shutil.which(self.args.node)
        katex = self.assets / "vendor/katex/katex.min.js"
        for paper in PAPERS:
            idx = [i for i in range(len(self.math)) if self.math_paper[i] == paper]
            if not idx:
                continue
            if not node or not katex.is_file():
                for i in idx:
                    results[i] = {"ok": False, "error": "node or vendored KaTeX not available"}
                continue
            payload = json.dumps({"macros": {k: katex_macro(v) for k, v in self.macros[paper].items()},
                                  "items": [{"tex": self.math[i][1], "display": self.math[i][2]} for i in idx]})
            proc = subprocess.run([node, str(TOOLS / "render_math.js"), str(katex)],
                                  input=payload.encode("utf-8"), stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, check=False)
            if proc.returncode:
                raise BuildError("math helper failed: %s" % proc.stderr.decode("utf-8", "replace")[-500:])
            for i, res in zip(idx, json.loads(proc.stdout.decode("utf-8"))):
                results[i] = res
        self.rendered = results

    def fill_math(self, text):
        def sub(m):
            i = int(m.group(1))
            res = self.rendered[i]
            if res["ok"]:
                return res["html"]
            return "<code class=\"tex-raw\">%s</code>" % esc(self.math[i][1])
        return texhtml.PH_RE.sub(sub, text)

    def report(self):
        cards = {}
        for i, (owner, tex, _) in enumerate(self.math):
            entry = cards.setdefault(owner, {"ok": True, "math_items": 0, "errors": []})
            entry["math_items"] += 1
            if not self.rendered[i]["ok"]:
                entry["ok"] = False
                entry["errors"].append({"tex": tex, "error": self.rendered[i]["error"]})
        for c in self.cards:
            cards.setdefault(c["id"], {"ok": True, "math_items": 0, "errors": []})
        for owner, message in self.problems:
            entry = cards.setdefault(owner, {"ok": True, "math_items": 0, "errors": []})
            entry["ok"] = False
            entry["errors"].append({"tex": None, "error": message})
        unresolved = sorted({(u["where"], u["kind"], u["key"]) for u in self.unresolved})
        return {
            "error_count": sum(len(v["errors"]) for v in cards.values()),
            "math_items": len(self.math),
            "unknown_commands": {k: sorted(v) for k, v in sorted(self.unknown.items())},
            "unresolved": [{"where": a, "kind": b, "key": c} for a, b, c in unresolved],
            "warnings": self.warnings,
            "cards": cards,
        }

    # ---- URLs and page shell ----------------------------------------------
    def url(self, path):
        return self.prefix + path

    def abs_url(self, path):
        return self.base + path

    def pdf_url(self, paper, page=None):
        p = PAPERS[paper]
        return "https://zenodo.org/records/%s/files/%s%s" % (p["record"], p["file"],
                                                             "#page=%d" % page if page else "")

    def person(self):
        return {"@type": "Person", "@id": self.abs_url("/") + "#author", "name": AUTHOR,
                "identifier": ORCID, "sameAs": [ORCID]}

    def article(self, paper):
        p = PAPERS[paper]
        return {"@type": "ScholarlyArticle", "@id": "https://doi.org/" + p["doi"], "name": p["title"],
                "headline": p["title"], "author": self.person(), "datePublished": p["date"],
                "identifier": {"@type": "PropertyValue", "propertyID": "DOI", "value": p["doi"]},
                "url": self.abs_url("/papers/%s/" % paper), "sameAs": "https://doi.org/" + p["doi"]}

    def licensed(self, ld, url):
        """The licence sits on the site's own WebSite and WebPage nodes, never on a paper's ScholarlyArticle."""
        nodes = [dict(n) for n in ld.get("@graph", [ld])]
        own = [n for n in nodes if n.get("@type") in ("WebSite", "WebPage")]
        if not own:
            page = {"@type": "WebPage", "@id": url, "url": url,
                    "mainEntity": [{"@id": n["@id"]} for n in nodes]}
            nodes.insert(0, page)
            own = [page]
        for n in own:
            n["license"] = CC_BY
            if "isPartOf" in n:
                n["isPartOf"] = dict(n["isPartOf"], license=CC_BY)
        return {"@graph": nodes} if len(nodes) > 1 or "@graph" in ld else nodes[0]

    def page(self, path, title, description, body, ld=None, extra_head="", scripts=(), indexed=True):
        url = self.abs_url(path)
        title = "%s \u00b7 %s" % (title, SITE_NAME)
        if ld is None:
            ld = {"@type": "WebPage", "@id": url, "name": title, "description": description,
                  "isPartOf": {"@type": "WebSite", "name": SITE_NAME, "url": self.abs_url("/")}}
        graph = {"@context": "https://schema.org"}
        graph.update(self.licensed(ld, url))
        ld_json = json.dumps(graph, ensure_ascii=False, sort_keys=True).replace("<", "\\u003c")
        section = "/" + path.strip("/").split("/")[0] + "/"
        nav = "".join("<a href=\"%s\"%s>%s</a>" % (self.url(href), " aria-current=\"page\"" if href == section else "",
                                                    label) for href, label in self.nav)
        card = self.abs_url("/assets/card.png")
        math_css = "<link rel=\"stylesheet\" href=\"%s\">\n" % self.url("/assets/katex/katex.min.css")
        built = " \u00b7 built %s" % esc(self.args.date) if self.args.date else ""
        doc = """<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title}</title>
<meta name="description" content="{desc}">
<meta name="author" content="{author}">
<link rel="canonical" href="{url}">
<meta property="og:type" content="website">
<meta property="og:site_name" content="{site}">
<meta property="og:title" content="{title}">
<meta property="og:description" content="{desc}">
<meta property="og:url" content="{url}">
<meta property="og:image" content="{card}">
<meta property="og:image:width" content="1200">
<meta property="og:image:height" content="630">
<meta name="twitter:card" content="summary_large_image">
<meta name="twitter:title" content="{title}">
<meta name="twitter:description" content="{desc}">
<meta name="twitter:image" content="{card}">
{extra}<link rel="icon" href="{icon}" type="image/svg+xml">
{math_css}<link rel="stylesheet" href="{css}">
<script type="application/ld+json">{ld}</script>
</head>
<body>
<a class="skip" href="#main">Skip to content</a>
<header class="site"><div class="wrap bar"><a class="brand" href="{home}">{site}</a><nav aria-label="Primary">{nav}</nav></div></header>
<main id="main" class="wrap">
{body}
</main>
<footer class="site"><div class="wrap"><p>{site} \u00b7 {framework} by <a href="{orcid}">{author}</a>{built}</p>
<p><a href="https://doi.org/{uts}">UTS doi:{uts}</a> \u00b7 <a href="https://doi.org/{letter}">Letter doi:{letter}</a> \u00b7 <a href="{register}">Contributed records</a> \u00b7 {witnesses}<a href="{llms}">llms.txt</a> \u00b7 <a href="{atlas}">atlas.json</a></p>
<p class="licence">Text, records and figures: <a href="{ccby}">CC BY 4.0</a>. Code: <a href="{mit}">MIT</a>. The papers keep the terms of their Zenodo records.</p></div></footer>
{scripts}<script src="{sitejs}" defer></script>
</body>
</html>
""".format(title=esc(title), desc=esc(description), author=AUTHOR, url=esc(url), site=SITE_NAME,
           card=esc(card), extra=extra_head, icon=self.url("/assets/favicon.svg"), math_css=math_css,
           css=self.url("/assets/style.css"), ld=ld_json, home=self.url("/"), nav=nav, body=body,
           framework=FRAMEWORK, orcid=ORCID, built=built, uts=PAPERS["uts"]["doi"],
           letter=PAPERS["letter"]["doi"], llms=self.url("/llms.txt"), register=self.url("/contributions/"),
           witnesses="<a href=\"%s\">%s</a> \u00b7 " % (self.url("/witnesses/"), WITNESSES) if self.witnesses else "",
           atlas=self.url("/atlas.json"),
           scripts="".join("<script src=\"%s\" defer></script>\n" % self.url(s) for s in scripts),
           sitejs=self.url("/assets/site.js"), ccby=CC_BY, mit=esc(self.repo_file("LICENSE")))
        rel = path.lstrip("/")
        if rel == "" or rel.endswith("/"):
            rel += "index.html"
        self.files[rel] = doc
        if indexed:
            self.pages.append(path)

    # ---- story fragments ---------------------------------------------------
    def fragment(self, name):
        path = self.story_dir / (name + ".html")
        if not path.is_file():
            raise BuildError("missing story fragment %s.html" % name)
        text = path.read_text(encoding="utf-8")
        meta = {}
        m = re.match(r"\s*<!--(.*?)-->", text, re.S)
        if m:
            for line in m.group(1).split("\n"):
                key, _, value = line.partition(":")
                if key.strip() in ("title", "description"):
                    meta[key.strip()] = value.strip()
            text = text[m.end():]
        for key in ("title", "description"):
            if not meta.get(key):
                raise BuildError("%s.html has no %s: line" % (name, key))
        return meta, text

    def resolve_ref(self, key, paper="uts"):
        return (self.label_card[paper].get(key) or self.label_card["uts"].get(key)
                or self.label_card["letter"].get(key) or self.by_id.get(key))

    def mark_label(self, card):
        """The text of the small mark after a sentence that states a result."""
        short = {"theorem": "Thm.", "proposition": "Prop.", "corollary": "Cor.",
                 "lemma": "Lemma", "classification": "Classif."}.get(card["kind"], card["kind"].title())
        return "%s %s %s" % (PAPERS[card["paper"]]["short"], short, card["number"])

    def marked_source(self, text, paper):
        """A fragment with its marks written out, for the plain-text editions."""
        def label_of(key):
            card = self.resolve_ref(key, paper)
            return self.mark_label(card) if card else None

        return guide_text.marked(text, label_of)

    def has_cast(self):
        return any(c["path"] == "/guide/cast/" for c in self.chapters)

    def notice_html(self):
        text = esc(GUIDE_NOTICE)
        if self.has_cast():
            text += " Terms are explained in <a href=\"%s\">the cast of characters</a>." % self.url("/guide/cast/")
        return "\n<p class=\"guide-notice\" role=\"note\">%s</p>\n" % text

    def notice_plain(self):
        if not self.has_cast():
            return GUIDE_NOTICE
        return "%s Terms are explained in the cast of characters: %s" % (GUIDE_NOTICE, self.abs_url("/guide/cast/"))

    def with_notice(self, body):
        """The notice goes after the page head, or after the title where there is no head."""
        head = next(guide_text.with_class(body, "guide-head"), None)
        at = head[3] if head else body.index("</h1>") + len("</h1>")
        return body[:at] + self.notice_html() + body[at:]

    def data_refs(self, name, page_path, text, paper="uts", source="story", used=None):
        inserts = []
        for m in re.finditer(r"<([a-zA-Z][\w-]*)\b[^>]*\bdata-ref\s*=[^>]*>", text):
            key = guide_text.attributes(m.group(0)).get("data-ref", "")
            if m.group(1) != "span":
                self.unresolved.append({"where": "story/%s.html" % name, "kind": "data-ref",
                                        "key": "%s (on <%s>, not on a span)" % (key, m.group(1))})
                continue
            found = guide_text.closing(text, m.end(), "span")
            if found is None:
                raise BuildError("%s.html: unclosed data-ref span %s" % (name, key))
            end = found[0]
            card = self.resolve_ref(key, paper)
            self.claims.append({"source": source, "page": page_path, "fragment": name + ".html", "data_ref": key,
                                "card_id": card["id"] if card else None,
                                "sentence": guide_text.text_of(text[m.end():end], one_line=True)})
            if card is None:
                self.unresolved.append({"where": "story/%s.html" % name, "kind": "data-ref", "key": key})
                continue
            if used is not None and card not in used:
                used.append(card)
            label = self.mark_label(card)
            inserts.append((end, " <a class=\"ref\" href=\"%s\" aria-label=\"Exact statement: %s\">%s</a>"
                            % (self.url("/results/%s/" % card["id"]), esc(label), esc(label).replace(" ", "\u00a0"))))
        for pos, piece in sorted(inserts, reverse=True):
            text = text[:pos] + piece + text[pos:]
        return text

    def page_links(self, owner, text):
        """<a data-page="N" [data-paper="letter"]> and <a data-chapter="NN"> become ordinary links."""
        def bad(kind, key):
            self.unresolved.append({"where": owner, "kind": kind, "key": key})

        def link(m):
            attrs = guide_text.attributes(m.group(0))
            if "data-page" in attrs:
                value, paper = attrs.pop("data-page"), attrs.pop("data-paper", "uts")
                if paper not in PAPERS:
                    bad("data-page", "unknown data-paper %r" % paper)
                elif not re.match(r"^[0-9]+$", value) or not 1 <= int(value) <= PAPERS[paper]["pages"]:
                    bad("data-page", "%r (%s has pages 1 to %d)" % (value, paper, PAPERS[paper]["pages"]))
                else:
                    attrs["href"] = self.pdf_url(paper, int(value))
            elif "data-chapter" in attrs:
                value = attrs.pop("data-chapter")
                chapter = self.by_order.get(int(value)) if re.match(r"^[0-9]+$", value) else None
                if chapter is None:
                    bad("data-chapter", value)
                else:
                    attrs["href"] = self.url(chapter["path"])
            else:
                return m.group(0)
            return guide_text.tag_with(attrs, "a")

        text = re.sub(r"<a\b[^>]*>", link, text)
        for m in re.finditer(r"<[a-zA-Z][^>]*\s(data-page|data-chapter)\s*=[^>]*>", text):
            bad(m.group(1), "on an element that is not a link: %s" % m.group(0)[:80])
        return text

    def inline_math(self, owner, paper, source):
        """Escaped plain text with its inline math queued for rendering."""
        out, last = [], 0
        for m in guide_text.INLINE_RX.finditer(source):
            out.append(esc(source[last:m.start()]))
            out.append(self.ctx[paper].add_math(owner, m.group(1) or m.group(2), False))
            self.math_paper.append(paper)
            last = m.end()
        out.append(esc(source[last:]))
        return "".join(out)

    def story(self, name, page_path, loaded=None, paper="uts", source="story", used=None):
        meta, text = loaded or self.fragment(name)
        owner = "story/%s.html" % name
        if self.prefix:  # the fragment's own root links; generated links carry the prefix already
            text = re.sub(r"(href|src)=\"/(?!/)", lambda m: "%s=\"%s/" % (m.group(1), self.prefix), text)
        text = self.page_links(owner, text)
        text = self.data_refs(name, page_path, text, paper, source, used)

        def math(m):
            display = m.group(1) is not None
            tex = html.unescape(m.group(1) if display else m.group(2)).strip()
            ph = self.ctx[paper].add_math(owner, tex, display)
            self.math_paper.append(paper)
            return "<div class=\"display\" tabindex=\"0\">%s</div>" % ph if display else ph

        text = guide_text.MATH_RX.sub(math, text)
        if source != "story":
            for m in re.finditer(r"\\[\[\]()]", re.sub(r"<pre\b.*?</pre>|<code\b.*?</code>", "", text, flags=re.S)):
                self.unresolved.append({"where": owner, "kind": "math-delimiter", "key": m.group(0)})
        if name == "home":
            teaser = self.teaser_html() if self.guide_index else ""
            text = re.sub(r"<p>\s*(\{\{guide_teaser\}\})\s*</p>", r"\1", text).replace("{{guide_teaser}}", teaser)

        text = text.replace("{{repo_url}}", esc(self.repo_url))
        if text.count("{{sky}}") > 1:
            raise BuildError("%s: the sky widget can appear once per page" % owner)
        for token, maker in (("sky", self.sky_html), ("grid", self.grid_html),
                             ("steps", self.steps_html), ("citations", self.citations_html)):
            if "{{%s}}" % token in text:
                piece = maker()
                text = text.replace("<p>{{%s}}</p>" % token, "{{%s}}" % token).replace("{{%s}}" % token, piece)

        def figure(m):
            if m.group(1) not in self.figures:
                self.unresolved.append({"where": owner, "kind": "figure", "key": m.group(1)})
                return ""
            return self.figure_html(m.group(1))

        text = re.sub(r"\{\{\s*figure\s+([0-9]+)\s*\}\}", figure, text)
        for m in re.finditer(r"\{\{[^}]*\}\}", text):
            self.unresolved.append({"where": owner, "kind": "placeholder", "key": m.group(0)})
        if not re.search(r"<h1\b", text):
            heading = "<h1>%s</h1>\n" % self.inline_math(owner, paper, meta["title"])
            head = next(guide_text.with_class(text, "guide-head"), None)
            at = 0
            if head:  # inside the head, under its kicker when it has one
                kicker = re.compile(r"\s*<(p|div|span)\b[^>]*\bkicker\b[^>]*>.*?</\1>", re.S).match(text, head[1])
                at = kicker.end() if kicker else head[1]
            text = text[:at] + heading + text[at:]
        first = re.search(r"</h1>", text).end()
        text = text[:first] + text[first:].replace("<h1", "<h2").replace("</h1>", "</h2>")
        return meta, text

    # ---- shared blocks -----------------------------------------------------
    def figure_html(self, number):
        fig = self.figures[number]
        name = "fig-%02d.png" % int(number)
        source = self.assets / "figures" / name
        if not source.is_file():
            raise BuildError("missing figure image %s" % name)
        width, height = png_size(source)
        caption = self.tex("figure-%s" % number, "uts", fig["caption_tex"])
        alt = cut(texhtml.title_text(fig["caption_tex"], self.refs["uts"]), 200)
        src = self.url("/assets/figures/" + name)
        page = fig.get("pdf_page")
        link = " <a href=\"%s\">UTS, p.\u00a0%d</a>" % (self.pdf_url("uts", page), page) if page else ""
        return ("<figure class=\"plate\" id=\"fig-{n}\"><a href=\"{src}\"><img src=\"{src}\" width=\"{w}\" "
                "height=\"{h}\" loading=\"lazy\" alt=\"{alt}\"></a><figcaption><strong>Figure {n}.</strong> "
                "{cap}{link}</figcaption></figure>").format(n=number, src=src, w=width, h=height,
                                                            alt=esc(alt), cap=caption, link=link)

    def sky_html(self):
        self.uses_sky = True
        buttons = "".join("<button type=\"button\" aria-pressed=\"%s\" data-pattern=\"%s\">%s</button>"
                          % ("true" if k == "sky" else "false", k, v)
                          for k, v in (("sky", "Full sky"), ("I", "Mark the zeros"),
                                       ("II", "Merge one pair"), ("D", "Merge both")))
        values = "".join("<div>\u03a8<sub>%d</sub><span>%s</span></div>" % (i, v)
                         for i, v in enumerate(["0.08", "0", "1", "0", "0.08"]))
        return """<figure class="sample night" aria-labelledby="skymap">
<div class="skyhead"><span class="kicker" id="skymap">One observer\u2019s sky (illustration)</span><span id="petrovName" class="pill">All directions</span></div>
<canvas id="snapshot" width="1160" height="580" role="img" aria-label="Tidal strength over the whole sky."></canvas>
<div class="strip"><span>Zero tide</span><i></i><span>Stronger tide</span></div>
<noscript><p>The interactive sky needs JavaScript.</p></noscript>
<div class="patterns" role="group" aria-label="Three example skies at one event: generic, one merged pair, two merged pairs">%s</div>
<figcaption id="petrovText" aria-live="polite">The colour shows the strength of the transverse tide in every direction.</figcaption>
<details><summary>The five Weyl scalars of this sky</summary><p>The sky above includes every direction of light. For convenience the five numbers below are given in one frame, a transverse frame. Marking the zeros shows directions that are already in this sky. Merging them changes the gravitational field.</p><div id="weylValues" aria-live="polite">%s</div></details>
</figure>""" % (buttons, values)

    def cell_cards(self, domain, question):
        return [c for c in self.cards if domain in (c.get("grid") or {}).get("domains", [])
                and question in [axis(q, QUESTIONS) for q in (c.get("grid") or {}).get("questions", [])]]

    def grid_html(self):
        head = "".join("<th scope=\"col\">%s</th>" % d.title() for d in DOMAINS)
        rows = []
        for q in QUESTIONS:
            cells = []
            for d in DOMAINS:
                cid = cell_id(d, q)
                row = self.table10.get(cid) or self.table3.get(cid) or {}
                guide = self.tex("open/" + cid, "uts", row.get("guiding_question", "")) if row else ""
                n = len(self.cell_cards(d, q))
                cells.append("<td data-domain=\"%s\"><a href=\"%s\"><span class=\"where\">%s \u00b7 %s</span></a>"
                             "<p>%s</p><p class=\"count\">%d result%s</p></td>"
                             % (d.title(), self.url("/open/%s/" % cid), d.title(), q, guide, n,
                                "" if n == 1 else "s"))
            rows.append("<tr><th scope=\"row\">%s</th>%s</tr>" % (q.capitalize(), "".join(cells)))
        return ("<div class=\"gridwrap\"><table class=\"grid\"><caption>Three domains, three questions</caption>"
                "<thead><tr><td></td>%s</tr></thead><tbody>%s</tbody></table></div>" % (head, "".join(rows)))

    def steps_html(self):
        items = "".join("<li>%s</li>" % self.tex("method/step-%d" % (i + 1), "uts",
                                                 s["tex"] if isinstance(s, dict) else s)
                        for i, s in enumerate(self.method.get("six_steps") or self.method.get("steps") or []))
        return "<ol class=\"steps\">%s</ol>" % items

    def bibtex(self, paper):
        p = PAPERS[paper]
        return ("@misc{Elbracht2026%s,\n  author    = {Elbracht, Oliver},\n  title     = {%s},\n"
                "  year      = {%s},\n  publisher = {Zenodo},\n  doi       = {%s},\n  note      = {%s}\n}"
                % (p["short"], p["title"], p["date"][:4], p["doi"], p["note"]))

    def plain_citation(self, paper):
        p = PAPERS[paper]
        return "%s, \u201c%s\u201d, %s, %s, Zenodo. doi:%s" % (AUTHOR, p["title"], p["note"], p["date"][:4], p["doi"])

    def citations_html(self):
        return "".join(
            "<h3>%s</h3><pre class=\"copy wraptext\" tabindex=\"0\"><code>%s</code></pre>"
            "<pre class=\"copy\" tabindex=\"0\"><code>%s</code></pre>"
            % (esc(p["title"]), esc(self.plain_citation(k)), esc(self.bibtex(k))) for k, p in PAPERS.items())

    def citation_meta(self, paper):
        p = PAPERS[paper]
        return "".join("<meta name=\"%s\" content=\"%s\">\n" % (k, esc(v)) for k, v in (
            ("citation_title", p["title"]), ("citation_author", AUTHOR),
            ("citation_publication_date", p["date"].replace("-", "/")), ("citation_doi", p["doi"]),
            ("citation_pdf_url", self.pdf_url(paper)), ("citation_publisher", "Zenodo")))

    def report_link(self, cid, noun):
        query = urllib.parse.urlencode({"template": self.args.issue_template, self.args.issue_field: cid,
                                        "title": "Problem with %s" % cid})
        return "<p><a href=\"%s\">Report a problem with this %s</a></p>" % (
            esc("%s/issues/new?%s" % (self.repo_url, query)), noun)

    # ---- contributed records -----------------------------------------------
    def free_text(self, owner, source):
        """Plain text with optional TeX: the math goes to the math renderer, everything else is escaped."""
        source, out, last = str(source), [], 0
        for m in FREE_MATH_RX.finditer(source):
            out.append(esc(source[last:m.start()]))
            display = m.group(1) is not None or m.group(2) is not None
            placeholder = self.ctx["uts"].add_math(owner, next(g for g in m.groups() if g is not None), display)
            self.math_paper.append("uts")
            out.append("<div class=\"display\" tabindex=\"0\">%s</div>" % placeholder if display else placeholder)
            last = m.end()
        out.append(esc(source[last:]))
        return "".join(out)

    def target_link(self, kind, target):
        if kind == "results":
            card = self.by_id[target]
            label = "%s \u00b7 %s" % (PAPERS[card["paper"]]["short"], self.name_of(card))
        else:
            label = "Open question: %s" % target
        return "<a href=\"%s\">%s</a>" % (self.url("/%s/%s/" % (kind, target)), esc(label))

    def bearing_block(self, target, level="h2"):
        rows = "".join("<li><a href=\"%s\">%s</a> <span class=\"muted\">%s</span></li>"
                       % (self.url("/contributions/%s/" % e["id"]), esc(e["card"].get("title", e["id"])),
                          esc((e["card"].get("contributor") or {}).get("credit_line", "")))
                       for e in self.bearing.get(target, []))
        return "<%s>%s</%s><ul>%s</ul>" % (level, BEARING, level, rows) if rows else ""

    def wording_html(self, cid, content):
        out = ["<div>%s</div>" % self.free_text(cid, cleaned(content.get("statement", "")))]
        for key, heading in (("hypotheses", "Hypotheses"), ("held_fixed", "What is held fixed")):
            if content.get(key):
                out.append("<h4>%s</h4><ul>%s</ul>" % (heading, "".join(
                    "<li>%s</li>" % self.free_text(cid, x) for x in cleaned(content[key]))))
        return "".join(out)

    def contribution_record(self, entry):
        """The entry of one admitted record in atlas.json."""
        cid, card = entry["id"], entry["card"]
        return {"id": cid, "kind": card.get("kind"), "title": card.get("title"),
                "credit_line": (card.get("contributor") or {}).get("credit_line"),
                "targets": [target for _, target in entry["targets"]], "revision": self.revision_of(cid),
                "status": self.status_of(cid), "path": "contributions/%s" % entry["folder"],
                "url": self.abs_url("/contributions/%s/" % cid)}

    def contribution_pages(self):
        items = []
        for entry in self.contributions:
            cid, card = entry["id"], entry["card"]
            title = str(card.get("title", cid))
            kind = str(card.get("kind", "")).replace("-", " ")
            credit = (card.get("contributor") or {}).get("credit_line", "")
            path = "/contributions/%s/" % cid
            targets = ", ".join(self.target_link(*t) for t in entry["targets"]) or NO_TARGET
            items.append("<li><p><a href=\"%s\">%s</a></p><p class=\"muted\">Kind: %s. Credit: %s</p>"
                         "<p>Bears on: %s</p><p class=\"muted\">Status: %s. Revision %d.</p></li>"
                         % (self.url(path), esc(title), esc(kind), esc(credit), targets,
                            esc(", ".join(e["status"] for e in self.status_of(cid))), self.revision_of(cid)))
            parts = ["<p class=\"kicker\">Contributed record \u00b7 %s</p><h1>%s</h1>" % (esc(kind), esc(title)),
                     self.disputed_block(cid, "record"),
                     "<section class=\"statement\" aria-label=\"Statement\"><h2>Statement</h2><div>%s</div></section>"
                     % self.free_text(cid, card.get("statement", ""))]
            for key, heading in (("hypotheses", "Hypotheses"), ("held_fixed", "What is held fixed")):
                rows = "".join("<li>%s</li>" % self.free_text(cid, x) for x in card.get(key) or [])
                parts.append("<h2>%s</h2>%s" % (heading, "<ul>%s</ul>" % rows if rows else "<p>None stated.</p>"))
            for key, heading in (("limits", "Limits"), ("falsifier", "What would refute it")):
                parts.append("<h2>%s</h2><div>%s</div>" % (heading, self.free_text(cid, card.get(key, ""))))
            parts.append("<h2>Bears on</h2><p>%s</p>" % targets)
            sources = []
            for source in card.get("sources") or []:
                line = "%s (role: %s)." % (esc(source.get("citation", "")),
                                           esc(ROLES.get(source.get("role"), source.get("role", ""))))
                if source.get("doi_or_arxiv"):
                    line += " DOI or arXiv: %s." % esc(source["doi_or_arxiv"])
                if source.get("locator"):
                    line += " Place: %s" % esc(source["locator"])
                sources.append("<li>%s</li>" % line)
            parts.append("<h2>Sources</h2>%s" % ("<ul>%s</ul>" % "".join(sources) if sources
                                                 else "<p>No source is named.</p>"))
            use = card.get("ai_use") or {}
            if use.get("used"):
                said = ["AI tools were used: %s." % esc(", ".join(use.get("tools") or []) or "not named")]
                for key, label in (("what_for", "What for"), ("verified_how", "How their output was checked")):
                    if use.get(key):
                        said.append("%s: %s" % (label, esc(use[key])))
            else:
                said = ["No AI tools were used."]
            parts.append("<h2>Use of AI tools</h2>%s" % "".join("<p>%s</p>" % x for x in said))
            parts.append("<h2>Credit</h2><p>%s</p>" % esc(credit))
            parts.append(self.status_block(cid, "record"))
            parts.append(self.history_block(cid, lambda content: self.wording_html(cid, content)))
            parts.append("<p><a href=\"%s\">Read the folder of this record in the repository</a></p>"
                         % esc("%s/tree/main/contributions/%s" % (self.repo_url,
                                                                  urllib.parse.quote(entry["folder"]))))
            parts.append(self.report_link(cid, "record"))
            self.page(path, "%s (%s)" % (cut(one_line(title), 60), cid),
                      cut("Contributed record %s: %s" % (cid, one_line(title))), "\n".join(parts))
        waiting = WAITING.replace("pull requests in the repository", "<a href=\"%s\">pull requests in the repository</a>"
                                  % esc(self.repo_url + "/pulls"))
        if items:
            body = "<p>%s %s</p><ul class=\"results\">%s</ul>" % (REGISTER_INTRO, waiting, "".join(items))
        else:
            body = "<p>%s</p><p>%s %s</p>" % (self.record_what(), NONE_ADMITTED, waiting)
        self.page("/contributions/", REGISTER,
                  "The records from contributors that have been admitted, with their credit lines and what they bear on.",
                  "<p class=\"kicker\">Contributions</p><h1>%s</h1>%s" % (REGISTER, body))

    def register_text(self):
        """The register as plain text for llms-full.txt. Every field stays on its own line."""
        out = ["", "# %s" % REGISTER, self.abs_url("/contributions/")]
        if not self.contributions:
            return out + ["", NONE_ADMITTED]
        for entry in self.contributions:
            record, card = self.contribution_record(entry), entry["card"]
            out += ["", "## %s: %s" % (entry["id"], one_line(record["title"])), record["url"], "",
                    "Kind: %s" % one_line(record["kind"]), "Credit: %s" % one_line(record["credit_line"]),
                    "Revision %d. Status: %s." % (record["revision"],
                                                  ", ".join(e["status"] for e in record["status"])),
                    "Bears on: %s" % (", ".join(record["targets"]) or "nothing named"),
                    "Statement: %s" % one_line(card.get("statement", ""))]
            for key, label in (("hypotheses", "Hypothesis"), ("held_fixed", "Held fixed")):
                out += ["%s: %s" % (label, one_line(x)) for x in card.get(key) or []]
            out += ["Limits: %s" % one_line(card.get("limits", "")),
                    "What would refute it: %s" % one_line(card.get("falsifier", ""))]
        return out

    # ---- witnesses and counterexamples ---------------------------------------
    def witness_line(self):
        """The line at the top of /results/ and /checks/."""
        if not self.witnesses:
            return ""
        return ("<p>See also <a href=\"%s\">%s</a>: the concrete examples that the two papers use.</p>"
                % (self.url("/witnesses/"), WITNESSES))

    def calculation_html(self, calculation):
        path = calculation["path"]
        shown = "<code>%s</code>" % esc(path)
        if calculation["where"] == "letter-deposit":
            doi = PAPERS["letter"]["doi"]
            return ("%s in the pack deposited with the Letter (<a href=\"https://doi.org/%s\">doi:%s</a>)"
                    % (shown, doi, doi))
        prefix = "checks/uts-supplement/Supplemental-Material/"
        folder = path[len(prefix):].split("/")[0] if path.startswith(prefix) else None
        if folder and any(s["id"] == folder for s in self.checks):
            return "<a href=\"%s#check-%s\"><code>%s</code></a>" % (self.url("/checks/"), esc(folder), esc(folder))
        return "<a href=\"%s\">%s</a>" % (esc(self.repo_file(path)), shown)

    def use_html(self, owner, use):
        paper, place = use["paper"], use["place"]
        where = "%s: %s" % ("Appendix" if place["appendix"] else "Section", self.tex(owner, paper, place["section"]))
        if place.get("subsection"):
            where += "<br>Subsection: %s" % self.tex(owner, paper, place["subsection"])
        parts = ["<p class=\"muted\">%s</p>" % where,
                 "<blockquote class=\"paper\">%s</blockquote>" % self.tex(owner, paper, use["quote_tex"], block=True)]
        if use.get("in_plain_words"):
            parts.append("<p data-plain>In plain words: %s</p>" % esc(use["in_plain_words"]))
        if use["results"]:
            parts.append("<p data-used-for>Used for: %s</p>"
                         % ", ".join(self.target_link("results", cid) for cid in use["results"]))
        return "<article class=\"witness-use\" data-paper=\"%s\" data-line=\"%d\">%s</article>" % (
            paper, use["line"], "".join(parts))

    def witness_section(self, entry):
        wid, owner = entry["id"], "witnesses/" + entry["id"]
        paper = "uts" if "uts" in entry["papers"] else "letter"  # for the sentences about the object itself
        parts = ["<h2>%s</h2>%s" % (esc(entry["name"]), self.tex(owner, paper, close_cut(entry["what_it_is"]), block=True))]
        if entry["exact"]:
            parts.append("<div>In the paper\u2019s words on its status: %s</div>"
                         % self.tex(owner, paper, close_cut(entry["exact"])))
        if entry["calculations"]:
            parts.append("<p>Calculation:</p><ul>%s</ul>" % "".join(
                "<li>%s</li>" % self.calculation_html(c) for c in entry["calculations"]))
        current = None
        for use in self.ordered_uses(entry):
            if use["paper"] != current:
                current = use["paper"]
                parts.append("<h3>%s</h3>" % WITNESS_PAPERS[current])
            parts.append(self.use_html(owner, use))
        return "<section class=\"witness\" id=\"%s\">%s</section>" % (wid, "".join(parts))

    def witnesses_page(self):
        if not self.witnesses:
            return
        parts = ["<p class=\"kicker\">Results</p><h1>%s</h1>" % WITNESSES,
                 "<p>%s</p>" % esc(WITNESS_LEAD % (len(self.witnesses),
                                                    sum(len(e["uses"]) for e in self.witnesses)))]
        for papers, heading in WITNESS_GROUPS:
            rows = "".join("<li><a href=\"#%s\">%s</a></li>" % (e["id"], esc(e["name"]))
                           for e in self.witnesses if tuple(sorted(set(e["papers"]))) == papers)
            if rows:
                parts.append("<h2>%s</h2><ul class=\"cols\">%s</ul>" % (heading, rows))
        parts += [self.witness_section(e) for e in self.witnesses]
        self.page("/witnesses/", WITNESSES,
                  "The concrete spacetimes, families and sets of data that the two papers use, with the paper\u2019s "
                  "own sentence for every place.", "\n".join(parts))

    def witnesses_used(self, cid):
        rows = "".join("<li><a href=\"%s#%s\">%s</a>%s</li>"
                       % (self.url("/witnesses/"), entry["id"], esc(entry["name"]),
                          "<br>%s" % esc(words) if words else "")
                       for entry, words in self.witnesses_at.get(cid, []))
        if not rows:
            return ""
        return "<section class=\"witnesses-used\"><h2>%s</h2><ul>%s</ul></section>" % (WITNESSES_USED, rows)

    def witness_record(self, entry):
        """The entry of one object in atlas.json."""
        named = {cid for use in entry["uses"] for cid in use["results"]}
        return {"id": entry["id"], "name": entry["name"], "papers": entry["papers"], "uses": len(entry["uses"]),
                "results": [c["id"] for c in self.cards if c["id"] in named],
                "url": self.abs_url("/witnesses/#" + entry["id"])}

    def witness_text(self):
        """The objects as plain text for llms-full.txt."""
        if not self.witnesses:
            return []
        out = ["", "# %s" % WITNESSES, self.abs_url("/witnesses/")]
        for entry in self.witnesses:
            owner = "witnesses/" + entry["id"]
            paper = "uts" if "uts" in entry["papers"] else "letter"
            out += ["", "## %s: %s" % (entry["id"], entry["name"]), "",
                    self.readable(close_cut(entry["what_it_is"]), paper, owner)]
            for use in self.ordered_uses(entry):
                short = PAPERS[use["paper"]]["short"]
                if use.get("in_plain_words"):
                    out += ["", "%s, in plain words: %s" % (short, use["in_plain_words"])]
                else:
                    out += ["", "%s, quotation: %s" % (short, self.readable(use["quote_tex"], use["paper"], owner))]
        return out

    # ---- pages ---------------------------------------------------------------
    def name_of(self, card):
        return "%s %s" % (card["kind"].title(), card["number"])

    def card_title(self, card):
        return texhtml.title_text(card.get("title") or "", self.refs[card["paper"]])

    def shown_title(self, card):
        """The descriptive title where there is one, else the paper's own heading."""
        return self.titled[card["id"]]["title"] if card["id"] in self.titled else self.card_title(card)

    def description_of(self, card):
        title = self.shown_title(card)
        return "%s of %s, p. %d%s. Statement as printed, with page, citation and status." % (
            self.name_of(card), PAPERS[card["paper"]]["brief"], card["pdf_page"], ": " + title if title else "")

    # ---- guide, questions, plain words ----------------------------------------
    def load_guide(self):
        """Read the optional inputs before any page is made: the navigation depends on them."""
        folder, problems = self.story_dir / "guide", []
        files = sorted(folder.glob("*.html")) if folder.is_dir() else []
        orders, slugs = {}, {}
        for path in files:
            label = "guide/" + path.name
            numbered = re.match(r"^\d+-([a-z0-9]+(?:-[a-z0-9]+)*)\.html$", path.name)
            if path.name not in ("index.html", "connections.html", "cast.html") and not numbered:
                problems.append("%s: not index.html, connections.html, cast.html or NN-slug.html" % label)
                continue
            meta, body = guide_text.header(path.read_text(encoding="utf-8"))
            missing = [k for k in ("title", "description", "order") if not meta.get(k)]
            if missing:
                problems.append("%s has no %s line" % (label, ", ".join(k + ":" for k in missing)))
                continue
            if not re.match(r"^[0-9]+$", meta["order"]):
                problems.append("%s: order is not an integer: %r" % (label, meta["order"]))
                continue
            paper = meta.get("paper") or "uts"
            if paper not in PAPERS:
                problems.append("%s: unknown paper %r" % (label, paper))
                continue
            item = {"name": "guide/" + path.stem, "meta": meta, "body": body, "paper": paper,
                    "order": int(meta["order"])}
            if path.name == "index.html":
                item["path"] = "/guide/"
                self.guide_index = item
                continue
            slug_ = numbered.group(1) if numbered else path.stem
            item["path"] = "/guide/%s/" % slug_
            if slug_ in slugs or slug_ == "index":
                problems.append("%s: slug %r is taken (%s)" % (label, slug_, slugs.get(slug_, "reserved")))
            if item["order"] in orders:
                problems.append("duplicate order number %d: %s and %s" % (item["order"], orders[item["order"]], label))
            slugs[slug_], orders[item["order"]] = label, label
            self.chapters.append(item)
        if files and not (folder / "index.html").is_file():
            problems.append("guide/ has chapters but no index.html")
        if problems:
            raise BuildError("guide: " + "; ".join(problems))
        self.chapters.sort(key=lambda c: c["order"])
        self.by_order = {c["order"]: c for c in self.chapters}
        path = self.story_dir / "faq.html"
        if path.is_file():
            meta, body = guide_text.header(path.read_text(encoding="utf-8"))
            missing = [k for k in ("title", "description") if not meta.get(k)]
            if missing:
                raise BuildError("faq.html has no %s line" % ", ".join(k + ":" for k in missing))
            self.faq = {"meta": meta, "body": body, "paper": "uts", "path": "/faq/"}
        if self.guide_index:
            self.nav.insert(0, ("/guide/", "Guide"))
        if self.faq:
            self.nav.append(("/faq/", "Questions"))

    def load_plain(self):
        path = self.story_dir / "plain.json"
        if not path.is_file():
            return
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except ValueError as exc:
            raise BuildError("plain.json: %s" % exc)
        if not isinstance(data, dict):
            raise BuildError("plain.json is not an object")
        problems = []
        for key, value in data.items():
            if key not in self.by_id:
                problems.append("%r is not a card id" % key)
            elif not (isinstance(value, dict) and isinstance(value.get("plain"), str) and value["plain"].strip()):
                problems.append("%r has no \"plain\" text" % key)
            else:
                self.plain[key] = " ".join(value["plain"].split())
        if problems:
            raise BuildError("plain.json: " + "; ".join(problems))
        for c in self.cards:
            if c["id"] in self.plain:
                self.claims.append({"source": "plain", "page": "/results/%s/" % c["id"], "fragment": "plain.json",
                                    "data_ref": c["id"], "card_id": c["id"], "sentence": self.plain[c["id"]]})

    def load_subjects(self):
        """The optional descriptive titles and subjects of the results; every problem is reported at once."""
        path = self.story_dir / "subjects.json"
        if not path.is_file():
            return
        try:
            data = cleaned(json.loads(path.read_text(encoding="utf-8")))
        except ValueError as exc:
            raise BuildError("subjects.json: %s" % exc)
        if not (isinstance(data, dict) and isinstance(data.get("subjects"), list)
                and isinstance(data.get("results"), dict)):
            raise BuildError("subjects.json is not an object with a \"subjects\" list and a \"results\" object")
        problems, subjects, used = [], {}, set()
        for at, item in enumerate(data["subjects"], 1):
            if not isinstance(item, dict):
                problems.append("subject %d is not an object" % at)
                continue
            sid, name, also = item.get("id"), item.get("name"), item.get("also")
            if not (isinstance(sid, str) and SUBJECT_ID.fullmatch(sid)):
                problems.append("subject %d: id %r is not a lower-case slug" % (at, sid))
                continue
            if sid in subjects:
                problems.append("subject id %r is used twice" % sid)
                continue
            if not (isinstance(name, str) and name.strip()):
                problems.append("subject %r has no name" % sid)
                name = ""
            if not (isinstance(also, list) and all(isinstance(x, str) for x in also)):
                problems.append("subject %r: \"also\" is not a list of strings" % sid)
                also = []
            subjects[sid] = {"id": sid, "name": one_line(name), "also": [one_line(x) for x in also]}
        problems += ["result %r has no entry" % c["id"] for c in self.cards if c["id"] not in data["results"]]
        for cid, entry in data["results"].items():
            if cid not in self.by_id:
                problems.append("%r is not a card id" % cid)
                continue
            if not isinstance(entry, dict):
                problems.append("result %r: the entry is not an object" % cid)
                continue
            problems += ["result %r: unknown key %r" % (cid, k) for k in sorted(set(entry) - {"title", "subjects"})]
            title = entry.get("title")
            title = one_line(title) if isinstance(title, str) else ""
            if not title:
                problems.append("result %r has no title" % cid)
            if len(title) > TITLE_LIMIT:
                problems.append("result %r: the title has %d characters, at most %d" % (cid, len(title), TITLE_LIMIT))
            if re.search(r"[$\\<>]", title):
                problems.append("result %r: the title is not plain text (no $, backslash, < or >)" % cid)
            ids = entry.get("subjects")
            if not (isinstance(ids, list) and 1 <= len(ids) <= 5):
                problems.append("result %r needs a list of 1 to 5 subjects" % cid)
            ids = ids if isinstance(ids, list) else []
            known = [x for x in ids if isinstance(x, str) and x in subjects]
            problems += ["result %r: unknown subject %r" % (cid, x) for x in ids
                         if not (isinstance(x, str) and x in subjects)]
            if len(known) != len(set(known)):
                problems.append("result %r names a subject twice" % cid)
            used.update(known)
            self.titled[cid] = {"title": title, "ids": known}
        problems += ["subject %r is used by no result" % sid for sid in subjects if sid not in used]
        if problems:
            raise BuildError("subjects.json: " + "; ".join(problems))
        self.subjects = list(subjects.values())

    def subject_names(self, cid):
        names = {s["id"]: s["name"] for s in self.subjects}
        return [names[sid] for sid in self.titled[cid]["ids"]]

    def subject_links(self, cid):
        """The subjects of one result, its main subject first, each linked to its place on /subjects/."""
        return "Subjects: " + "; ".join(
            "<a href=\"%s#%s\">%s</a>" % (self.url("/subjects/"), sid, esc(name))
            for sid, name in zip(self.titled[cid]["ids"], self.subject_names(cid)))

    def search_text(self, c):
        """What the search box of /results/ looks through for one result."""
        terms = [self.titled[c["id"]]["title"], "%s %s" % (PAPERS[c["paper"]]["short"], self.name_of(c))]
        for s in self.subjects:
            if s["id"] in self.titled[c["id"]]["ids"]:
                terms += [s["name"]] + s["also"]
        return folded(" ".join(terms))

    def plain_title(self, item):
        return texhtml.title_text(item["meta"]["title"], self.refs[item["paper"]])

    def plain_description(self, item):
        return texhtml.title_text(item["meta"]["description"], self.refs[item["paper"]])

    def chapter_list(self):
        rows = []
        for c in self.chapters:
            owner = "story/%s.html" % c["name"]
            rows.append("<li><a href=\"%s\">%s</a><p>%s</p></li>"
                        % (self.url(c["path"]), self.inline_math(owner, c["paper"], c["meta"]["title"]),
                           self.inline_math(owner, c["paper"], c["meta"]["description"])))
        return "<ol class=\"chapterlist\" start=\"0\">%s</ol>" % "".join(rows)

    def teaser_html(self):
        return ("<section class=\"guide guide-teaser\"><h2><a href=\"%s\">Guide</a></h2>%s</section>"
                % (self.url("/guide/"), self.chapter_list()))

    def chapter_nav(self, item):
        order = self.chapters
        if item is self.guide_index:
            previous, following = None, order[0] if order else None
        else:
            at = order.index(item)
            previous = order[at - 1] if at else None
            following = order[at + 1] if at + 1 < len(order) else None
        links = []
        if previous:
            links.append("<a class=\"button ghost\" rel=\"prev\" href=\"%s\">Previous: %s</a>"
                         % (self.url(previous["path"]), esc(self.plain_title(previous))))
        links.append("<a class=\"button ghost all\" href=\"%s\">All chapters</a>" % self.url("/guide/"))
        if following:
            links.append("<a class=\"button ghost\" rel=\"next\" href=\"%s\">Next: %s</a>"
                         % (self.url(following["path"]), esc(self.plain_title(following))))
        return "<nav class=\"pager chapters\" aria-label=\"Chapters\">%s</nav>" % "".join(links)

    def guide_ld(self, item, title, description):
        url = self.abs_url(item["path"])
        trail = [("Home", "/"), ("Guide", "/guide/")]
        if item is not self.guide_index:
            trail.append((title, item["path"]))
        crumbs = {"@type": "BreadcrumbList", "@id": url + "#breadcrumb", "itemListElement": [
            {"@type": "ListItem", "position": i + 1, "name": n, "item": self.abs_url(u)}
            for i, (n, u) in enumerate(trail)]}
        article = {"@type": "Article", "@id": url + "#article", "headline": title, "description": description,
                   "author": self.person(), "isBasedOn": "https://doi.org/" + PAPERS[item["paper"]]["doi"],
                   "license": CC_BY, "inLanguage": "en", "url": url}
        page = {"@type": "WebPage", "@id": url, "url": url, "name": title, "description": description,
                "mainEntity": {"@id": article["@id"]}, "breadcrumb": {"@id": crumbs["@id"]},
                "isPartOf": {"@type": "WebSite", "name": SITE_NAME, "url": self.abs_url("/")}}
        return {"@graph": [page, article, crumbs]}

    def guide_page(self, item):
        self.uses_sky = False
        used = []
        meta, body = self.story(item["name"], item["path"], (item["meta"], item["body"]), item["paper"], "guide", used)
        body = self.with_notice(body)
        if item is self.guide_index:
            body += "<section class=\"allchapters\"><h2>All chapters</h2>%s</section>" % self.chapter_list()
        if used:
            body += "<section class=\"onpage\"><h2>Results on this page</h2><ul>%s</ul></section>" % "".join(
                "<li><a href=\"%s\">%s \u00b7 %s</a></li>"
                % (self.url("/results/%s/" % c["id"]), PAPERS[c["paper"]]["short"], esc(self.name_of(c)))
                for c in used)
        body = "<div class=\"guide\">\n%s\n%s\n</div>" % (body, self.chapter_nav(item))
        title, description = self.plain_title(item), self.plain_description(item)
        self.page(item["path"], "%s \u00b7 Guide" % title, description, body,
                  self.guide_ld(item, title, description), scripts=("/assets/sky.js",) if self.uses_sky else ())
        self.guide_texts.append((item, self.guide_source(item)))

    def guide_source(self, item):
        """The chapter as plain text, from its source: tags stripped, math kept as TeX."""
        body = re.sub(r"<h1\b.*?</h1>", "", item["body"], count=1, flags=re.S)
        body = body.replace("{{repo_url}}", self.repo_url)
        body = re.sub(r"\{\{\s*figure\s+([0-9]+)\s*\}\}", r"<p>[Figure \1, shown on the page]</p>", body)
        body = body.replace("{{grid}}", "<p>[The grid of domains and questions, shown on the page]</p>")
        body = body.replace("{{steps}}", "<p>[The six steps, shown on the page]</p>")
        body = re.sub(r"\{\{\s*(sky|citations|guide_teaser)\s*\}\}", "", body)
        return guide_text.text_of(self.marked_source(body, item["paper"]))

    def faq_page(self):
        self.uses_sky = False
        item = self.faq
        blocks = guide_text.questions(item["body"])
        problems = ["no <section class=\"qa\"> block"] if not blocks else []
        for i, q in enumerate(blocks):
            if not guide_text.text_of(q["question"], one_line=True):
                problems.append("block %d has no <h2> question" % (i + 1))
            elif not guide_text.text_of(q["answer"], one_line=True):
                problems.append("block %d has no answer" % (i + 1))
        if problems:
            raise BuildError("faq.html: " + "; ".join(problems))
        source, listed, entities = item["body"], [], []
        for i, q in reversed(list(enumerate(blocks))):
            attrs = dict(q["attrs"])
            attrs.setdefault("id", "q-%d" % (i + 1))
            start, end = q["open"]
            source = source[:start] + guide_text.tag_with(attrs, "section") + source[end:]
        for i, q in enumerate(blocks):
            anchor = q["attrs"].get("id") or "q-%d" % (i + 1)
            asked = guide_text.text_of(q["question"], one_line=True)
            listed.append("<li><a href=\"#%s\">%s</a></li>"
                          % (esc(anchor), self.inline_math("story/faq.html", "uts", asked)))
            entities.append({"@type": "Question", "name": asked, "acceptedAnswer": {
                "@type": "Answer",
                "text": guide_text.text_of(self.marked_source(q["answer"], "uts"), one_line=True)}})
        used = []
        meta, body = self.story("faq", "/faq/", (item["meta"], source), "uts", "faq", used)
        if used:  # at least one marked sentence
            body = self.with_notice(body)
        self.faq_text = (bool(used), self.guide_source(item))
        first = next(guide_text.with_class(body, "qa"))[0].start()
        body = "%s<ul class=\"qlist\">%s</ul>\n%s" % (body[:first], "".join(listed), body[first:])
        title, description = self.plain_title(item), self.plain_description(item)
        url = self.abs_url("/faq/")
        page = {"@type": "WebPage", "@id": url, "url": url, "name": title, "description": description,
                "isPartOf": {"@type": "WebSite", "name": SITE_NAME, "url": self.abs_url("/")}}
        faq = {"@type": "FAQPage", "@id": url + "#faq", "mainEntity": entities}
        self.page("/faq/", title, description, "<div class=\"guide faq\">\n%s\n</div>" % body,
                  {"@graph": [page, faq]}, scripts=("/assets/sky.js",) if self.uses_sky else ())

    def plain_block(self, c):
        if c["id"] not in self.plain:
            return ""
        return ("<section class=\"plain\" aria-label=\"In plain words\"><h2>In plain words</h2><p>%s</p>"
                "<p class=\"muted\">%s</p></section>"
                % (self.inline_math(c["id"], c["paper"], self.plain[c["id"]]), esc(PLAIN_NOTE)))

    def build_pages(self):
        self.load_guide()
        self.load_plain()
        self.load_subjects()
        self.uses_sky = False
        for name, path in (("home", "/"), ("method", "/method/"), ("contribute", "/contribute/"),
                           ("about", "/about/"), ("papers", "/papers/")):
            self.uses_sky = False
            meta, body = self.story(name, path)
            if name == "papers":
                for key in PAPERS:
                    body = re.sub(r"(<section\b[^>]*data-paper=\"%s\"(?:(?!</section>).)*?)preprint, \d{4}" % key,
                                  lambda m: m.group(1) + published(key), body, flags=re.S)
            title = meta["title"]
            ld, head = None, ""
            if name == "home":
                # the block follows the section with the sky figure, so that the question and the figure come first
                start = body.find('<section id="sky"')
                end = body.find("</section>", start if start >= 0 else 0)
                at = end + len("</section>") if end >= 0 else 0
                body = body[:at] + "\n" + pitch_html(self.pitch) + body[at:]
                self.summary = meta["description"]
                ld = {"@graph": [{"@type": "WebSite", "@id": self.abs_url("/") + "#site", "name": SITE_NAME,
                                  "alternateName": FRAMEWORK, "url": self.abs_url("/"),
                                  "description": meta["description"],
                                  "author": {"@id": self.abs_url("/") + "#author"}}, self.person()]}
            if name == "papers":
                entries = []
                for tag in re.findall(r"<section\b[^>]*>", body):
                    key = re.search(r"data-paper=\"([^\"]*)\"", tag)
                    if "paper-entry" in tag and key and key.group(1) in PAPERS:
                        entries.append(key.group(1))
                entries = entries or list(PAPERS)
                ld = {"@graph": [self.article(p) for p in entries]}
                head = "".join(self.citation_meta(p) for p in entries)
                body += "<section><h2>Paper pages and bibliographies</h2><ul>%s</ul></section>" % "".join(
                    "<li><a href=\"%s\">%s: results and references</a></li>"
                    % (self.url("/papers/%s/" % k), esc(p["title"])) for k, p in PAPERS.items())
            self.page(path, title, meta["description"], body, ld, head,
                      ("/assets/sky.js",) if self.uses_sky else ())
        for paper in PAPERS:
            self.paper_page(paper)
        self.results_index()
        self.subjects_page()
        self.checks_page()
        for card in self.cards:
            self.result_page(card)
        self.open_pages()
        self.contribution_pages()
        self.witnesses_page()
        if self.guide_index:
            for item in [self.guide_index] + self.chapters:
                self.guide_page(item)
        if self.faq:
            self.faq_page()
        self.page("/404.html", "Page not found",
                  "This address does not exist on the Relativity Atlas.",
                  "<h1>Page not found</h1><p>Try the <a href=\"%s\">results</a> or the <a href=\"%s\">start page</a>.</p>"
                  % (self.url("/results/"), self.url("/")), indexed=False)

    def paper_page(self, paper):
        p = PAPERS[paper]
        path = "/papers/%s/" % paper
        head = self.citation_meta(paper)
        abstract = ""
        if paper == "uts" and self.method.get("abstract"):
            abstract = "<h2>Abstract</h2>" + self.tex("abstract", "uts", self.method["abstract"]["tex"], block=True)
        results = "".join("<li><a href=\"%s\">%s</a> <span class=\"muted\">p.\u00a0%d</span></li>"
                          % (self.url("/results/%s/" % c["id"]), esc(self.name_of(c)), c["pdf_page"])
                          for c in self.cards if c["paper"] == paper)
        entries = []
        for e in self.bib:
            if e.get("paper", "uts") != paper:
                continue
            entries.append("<li id=\"bib-%s\"><span class=\"bibno\">[%s]</span> %s</li>"
                           % (esc(e.get("number") or e["key"]), esc(e.get("number") or e["key"]),
                              self.tex("bib/%s/%s" % (paper, e["key"]), paper, e.get("text_tex") or e.get("text", ""))))
        body = ("<p class=\"kicker\">Paper</p><h1>%s</h1><p>%s \u00b7 %s \u00b7 "
                "<a href=\"https://doi.org/%s\">doi:%s</a></p><p class=\"actions\"><a class=\"button\" href=\"%s\">"
                "Read the PDF</a></p>%s<h2>Numbered results</h2><ul class=\"cols\">%s</ul>"
                "<h2>How to cite</h2><pre class=\"copy\" tabindex=\"0\"><code>%s</code></pre>"
                "<h2>References</h2><ul class=\"bib\">%s</ul>"
                % (esc(p["title"]), AUTHOR, published(paper), p["doi"], p["doi"], self.pdf_url(paper), abstract,
                   results, esc(self.bibtex(paper)), "".join(entries)))
        self.page(path, "%s: paper, results and references" % p["title"],
                  cut("%s by %s. DOI %s. Numbered results with their pages, and the reference list."
                      % (p["title"], AUTHOR, p["doi"]), 250),
                  body, dict(self.article(paper)), head)

    def status_of(self, cid):
        """The statuses in force on the current revision."""
        return self.status.get(cid, {}).get("status") or [{"status": "stated", "evidence": {}}]

    def revision_of(self, cid):
        return self.status.get(cid, {}).get("revision") or len(self.revisions.get(cid, [])) or 1

    def history_of(self, cid):
        return self.status.get(cid, {}).get("history") or []

    def earlier_revisions(self, c):
        """The superseded wordings of a card, with citation keys as printed reference numbers."""
        kept = len(self.unresolved)
        out = [{"revision": e["revision"], "date": e["date"], "reason": e["reason"],
                "statement_tex": self.public(e["content"].get("statement_tex", ""), c["paper"], c["id"])}
               for e in self.revisions.get(c["id"], [])[:-1]]
        del self.unresolved[kept:]  # an old wording may name a label or a key that no longer exists
        return out

    @staticmethod
    def evidence_html(evidence):
        out = []
        for key, value in sorted(evidence.items()):
            shown = esc(str(value))
            if str(value).startswith("https://"):
                shown = "<a href=\"%s\">%s</a>" % (shown, shown)
            out.append("%s: %s" % (esc(key), shown))
        return "; ".join(out)

    def open_disputes(self, cid):
        """The objections in force on the current revision; every place that marks a dispute asks here."""
        return [e for e in self.status_of(cid) if e["status"] == "disputed"]

    def disputed_mark(self, cid):
        """The word beside the entry of a disputed result in a list, else nothing."""
        return " <strong class=\"disputed\">disputed</strong>" if self.open_disputes(cid) else ""

    def disputed_block(self, cid, noun="result"):
        out = []
        for entry in self.open_disputes(cid):
            issue = esc(str(entry["evidence"]["issue_id"]))
            reason = " %s" % esc(entry["reason"]) if entry.get("reason") else ""
            since = entry.get("raised_on_revision")
            head = "Disputed since revision %d." % since if since else "Disputed."
            out.append("<aside class=\"plain disputed\" role=\"note\"><p><strong>%s</strong> An objection "
                       "to this %s is open (since %s): <a href=\"%s\">%s</a>.%s</p></aside>"
                       % (head, noun, esc(entry.get("date", "")), issue, issue, reason))
        return "".join(out)

    def history_block(self, cid, wording_of):
        """Earlier wordings, and statuses that are no longer in force. Empty when there are none.
        wording_of turns the stored content of a revision into HTML."""
        parts = []
        revisions = self.revisions.get(cid, [])
        for old, new in zip(revisions, revisions[1:]):
            kept = len(self.unresolved)
            wording = wording_of(old["content"])
            del self.unresolved[kept:]
            parts.append("<h3>Wording of revision %d (%s)</h3>%s<p class=\"muted\">Replaced by revision %d on %s. "
                         "Reason: %s</p>" % (old["revision"], esc(old["date"]), wording, new["revision"],
                                             esc(new["date"]), esc(new["reason"])))
        rows = []
        for entry in self.history_of(cid):
            if entry["state"] == "lifted":
                what = "assigned %s, lifted %s" % (entry["assigned"], entry["date"])
            else:
                what = "assigned %s; not in force since a later revision" % entry["date"]
            evidence = self.evidence_html(entry["evidence"])
            rows.append("<li><p><strong>%s</strong> (revision %d): %s.%s</p>%s</li>"
                        % (esc(entry["status"]), entry["revision"], esc(what),
                           " Reason: %s" % esc(entry["reason"]) if entry.get("reason") else "",
                           "<p class=\"muted\">%s</p>" % evidence if evidence else ""))
        if rows:
            parts.append("<h3>Statuses no longer in force</h3><ul>%s</ul>" % "".join(rows))
        if not parts:
            return ""
        return "<section class=\"history\"><h2>History of this record</h2>%s</section>" % "".join(parts)

    def repo_file(self, path):
        return "%s/blob/main/%s" % (self.repo_url, urllib.parse.quote(path))

    def checks_page(self):
        rows = []
        date = self.checks[0]["replay"]["date"] if self.checks else ""
        for s in self.checks:
            described = "".join("<h3>%s</h3><pre class=\"wraptext\" tabindex=\"0\">%s</pre>"
                                % (h, esc(self.public(s[k], "uts", "checks/" + s["id"])))
                                for k, h in (("computes", "What the script computes"),
                                             ("supports", "The statement of the paper it supports")) if s[k])
            places = [self.readable(x, "uts", "checks/" + s["id"]) for x in s["locations"]]
            where = ("<p class=\"muted\">Paper locations named: %s</p>" % esc("; ".join(places))) if places else ""
            control = {True: "yes", False: "no", None: "not recorded"}[s["control_shipped"]]
            tied, linked = [], ""
            for rel in s["related"]:
                card = self.by_id[rel["card"]]
                tied.append("<li><a href=\"%s\">%s \u00b7 %s</a>%s</li>"
                            % (self.url("/results/%s/" % card["id"]), PAPERS[card["paper"]]["short"],
                               esc(self.name_of(card)), self.link_sentences(rel)))
            if tied:
                linked = "<p>%s</p><ul class=\"linked\">%s</ul>" % (TIED_RESULTS, "".join(tied))
            rows.append("<tr class=\"check-row\" id=\"check-%s\"><td><a href=\"%s\"><code>%s</code></a></td>"
                        "<td>%s<details><summary>README description</summary>%s%s</details>%s</td>"
                        "<td>%s</td><td>Control shipped: %s</td></tr>"
                        % (esc(s["id"]), esc(self.repo_file(s["path"])), esc(s["path"].split("/", 3)[-1]),
                           esc(s["summary"] or ""), described, where, linked, esc(run_text(s["replay"])), control))
        note = ""
        if rows:
            note = ("<p>Each script was run once by the maintainer on %s in a clean copy. A run shows that the "
                    "script reproduces its recorded output, nothing more. It is not the status \u201creplayed\u201d "
                    "of a result record, which also requires a control that fails.</p>" % esc(date))
        if rows and self.environment:
            note += ("<p class=\"muted\">Versions used: Python %s, SymPy %s.</p>"
                     % (esc(self.environment["python"]), esc(self.environment["sympy"])))
        body = ("<p class=\"kicker\">Checks</p><h1>The deposited scripts</h1><p>%d scripts of the supplement to "
                "%s.</p>%s%s<table class=\"record checks\"><thead><tr><th scope=\"col\">Script</th>"
                "<th scope=\"col\">What it reproduces</th><th scope=\"col\">Run on %s</th>"
                "<th scope=\"col\">Control</th></tr></thead><tbody>%s</tbody></table>"
                % (len(rows), esc(PAPERS["uts"]["name"]), self.witness_line(), note, esc(date), "".join(rows)))
        self.page("/checks/", "Checks",
                  "The deposited scripts of the supplement: what each reproduces, how its run ended, and whether "
                  "it ships a control.", body)

    def script_records(self, c):
        """The links of a card, with the three texts its page shows."""
        return [{"script": s["id"], "file": s["path"].split("/", 2)[-1], "path": s["path"], "basis": rel["basis"],
                 "supports": rel["supports"], "leaves_open": rel["leaves_open"], "kind": rel["kind"]}
                for s, rel in self.related.get(c["id"], [])]

    @staticmethod
    def link_sentences(rel):
        return "".join("<p>%s: %s</p>" % (label, esc(rel[key])) for key, label in LINK_LABELS)

    def scripts_block(self, c):
        rows = []
        for script, rel in self.related.get(c["id"], []):
            rows.append("<li><p><a href=\"%s\"><code>%s</code></a></p>%s</li>"
                        % (self.url("/checks/") + "#check-" + esc(script["id"]),
                           esc(script["path"].split("/", 3)[-1]), self.link_sentences(rel)))
        if rows:
            return "<h2>%s</h2><ul class=\"linked\">%s</ul>" % (LINKED_HEADING, "".join(rows))
        if c["paper"] == "letter":
            return "<h2>Deposited calculations</h2><p>%s</p>" % esc(NO_LINK_LETTER)
        before, after = NO_LINK.split("Checks")
        return "<h2>Deposited calculations</h2><p>%s<a href=\"%s\">Checks</a>%s</p>" % (before, self.url("/checks/"), after)

    def repository_lines(self):
        """Where the repository is, what it holds and how to check and to object, as Markdown list lines."""
        r = self.repo_url
        return [
            "- Repository: %s (the records behind this site, the tools, the deposited calculations, the Lean package, and "
            "byte copies of the two papers and of the Letter's deposited files under papers/)" % r,
            "- Index of the results with titles and subjects, inside the repository: %s/blob/main/RESULTS.md" % r,
            "- Deposited calculations of The Unrestricted Tidal Sky: %s/tree/main/checks/uts-supplement "
            "(%d scripts with their recorded outputs; %s says what each computes)" % (r, len(self.checks), self.abs_url("/checks/")),
            "- To reproduce them: Python 3 with SymPy; each script compares what it computes with the values printed in the paper; "
            "the commands are in the section \"Run the checks\" of %s/blob/main/README.md" % r,
            "- Lean 4 package of the Letter: %s/tree/main/formal/letter (it machine-checks algebraic steps of the "
            "Letter's proofs; the Letter says its principal theorem is not formalized end to end; no result carries "
            "the status formally-checked)" % r,
        ] + (["- Witnesses and counterexamples used by the two papers: %s" % self.abs_url("/witnesses/")]
             if self.witnesses else []) + [
            "- To object to a result, point to earlier work or answer an open question: %s/issues/new/choose" % r,
            "- Rules for contributions and statuses: %s/blob/main/CONTRIBUTING.md and %s/blob/main/GOVERNANCE.md" % (r, r),
        ]

    def record_what(self):
        """One sentence on what a contributed record is, with the way to the rules."""
        return RECORD_WHAT.replace("Contribute", "<a href=\"%s\">Contribute</a>" % self.url("/contribute/"))

    def sentence_html(self, cid, row):
        """A quoted sentence with its origin. The Letter's sentences are TeX; the pack's are shown as written."""
        if row["source"] == "Letter":
            origin, text = "From the Letter", self.tex(cid, "letter", row["quote"])
        else:
            origin = "From the pack, %s, line %d (excerpt, markup removed)" % (esc(row["file"]), row["line"])
            text = esc(plain_markdown(row["quote"]))
        if row.get("position"):
            origin += ", " + esc(row["position"])
        return "<p data-sentence=\"%s:%d\">%s: %s</p>" % (esc(row["file"]), row["line"], origin, text)

    def ties_html(self, cid, rows, what="them"):
        """One line on where the tie is made, then each distinct tying sentence once."""
        ties = distinct_sentences(rows)
        lead = TIED_BY[tuple(sorted({row["source"] for row in ties}))] % what
        return "<p>%s</p>%s" % (lead, "".join(self.sentence_html(cid, row) for row in ties))

    @staticmethod
    def computed_words(program):
        """The opening words of the pack on a program: quoted lines that follow each other, without comment marks."""
        rows = program["computes"]
        taken = rows[:1]
        for row in rows[1:]:
            if row["file"] != taken[-1]["file"] or row["line"] != taken[-1]["line"] + 1:
                break
            taken.append(row)
        return " ".join(" ".join(re.sub(r'^(?:#+\s*|""")|"""$', "", c["quote"]) for c in taken).split())

    def program_row(self, program):
        words = first_sentence(self.computed_words(program))
        shown = words[:1].isupper() and words.endswith(".") and len(words) <= 200
        return "<li data-program=\"%s\"><p><code>%s</code></p>%s</li>" % (
            esc(program["file"]), esc(program["file"]),
            "<p data-description>%s</p>" % esc(words) if shown else "")

    def programs_block(self, cid, programs):
        doi = PAPERS["letter"]["doi"]
        entries = [p for p in programs if is_entry_point(p["file"])]
        rest, after = len(programs) - len(entries), ""
        if rest:
            after = ("<p>%d further %s of the pack %s listed in "
                     "<a href=\"%s\">this record\u0027s JSON</a>.</p>"
                     % (rest, "file" if rest == 1 else "files", "is" if rest == 1 else "are",
                        self.url("/results/%s/card.json" % cid)))
        return ("<section class=\"letter-programs\"><h2>%s</h2><p>%s (<a href=\"https://doi.org/%s\">doi:%s</a>). %s</p>"
                "%s<ul class=\"linked\">%s</ul>%s</section>"
                % (esc(PROGRAMS_HEADING), esc(PROGRAMS_LINE), doi, doi, PROGRAMS_ELSEWHERE,
                   self.ties_html(cid, [p["tie"] for p in programs]),
                   "".join(self.program_row(p) for p in entries), after))

    def words_of_module(self, module):
        words = self.module_words.get(module, "")
        if not words.endswith("."):
            raise BuildError("formal/letter/README.md has no sentence on the module %s" % module)
        return words

    def module_block(self, module, steps):
        words = "".join("<code>%s</code>" % esc(part) if i % 2 else esc(part)
                        for i, part in enumerate(self.words_of_module(module).split("`")))
        rows = []
        for s in steps:
            link = "%s#L%d" % (self.repo_file("formal/letter/" + s["file"]), s["line"])
            rows.append("<li data-declaration=\"%s\"><p><a href=\"%s\"><code>%s</code></a></p><p>Axioms: %s.</p></li>"
                        % (esc(s["declaration"]), esc(link), esc(s["declaration"]),
                           esc(", ".join(s["axioms"]) or "none")))
        one = len(steps) == 1
        statements = self.repo_file("formal/letter/%s/Statements.lean" % module.replace(".", "/"))
        return ("<div data-module=\"%s\"><h3><code>%s</code>: %d %s tied to this result</h3>"
                "<p>In the package\u0027s words: <span data-module-words>%s</span></p>"
                "<p><a href=\"%s\">statements</a></p>"
                "<details><summary>The %d %s</summary><ul class=\"linked\">%s</ul></details></div>"
                % (module, module, len(steps), "theorem" if one else "theorems", words, esc(statements),
                   len(steps), "theorem" if one else "theorems", "".join(rows)))

    def route_blocks(self, cid):
        """For a result of the Letter: its programs in the deposit and the Lean declarations for steps of it."""
        route = self.routes.get(cid)
        if route is None:
            return ""
        out = []
        if route["programs"]:
            out.append(self.programs_block(cid, route["programs"]))
        formal = ["<h2>%s</h2>" % FORMAL_HEADING]
        argument = route.get("formal_steps_of_the_argument")
        if argument:
            formal.append("<p>%s</p>%s" % (esc(argument["note"]), self.sentence_html(cid, argument["quote"])))
        steps = (argument["steps"] if argument else []) + route["formal_steps"]
        if steps:
            formal.append(self.ties_html(cid, [s["tie"] for s in steps], "these steps"))
            formal += [self.module_block(m, group) for m, group in by_module(steps)]
        else:
            formal.append("<p>%s</p>" % NO_FORMAL)
        if route["not_formalised"]:
            formal.append("<p>%s</p><ul>%s</ul>" % (NOT_FORMALISED, "".join(
                "<li>%s</li>" % self.sentence_html(cid, row) for row in route["not_formalised"])))
        out.append("<section class=\"letter-formal\">%s</section>" % "".join(formal))
        return "\n".join(out)

    def status_block(self, cid, noun="result"):
        items = []
        for entry in self.status_of(cid):
            name = entry["status"]
            evidence = entry.get("evidence") or {}
            if name == "checked-as-disclosed":
                proof = self.disclosure_evidence(evidence)
            else:
                text = self.evidence_html(evidence)
                if entry.get("date"):
                    text = "%s; assigned %s by %s" % (text, esc(entry["date"]), esc(entry.get("by", "")))
                    if entry.get("reason"):
                        text += "; " + esc(entry["reason"])
                proof = "<br><span class=\"muted\">%s</span>" % text if text else ""
            items.append("<dt><strong>%s</strong></dt><dd>%s%s</dd>"
                         % (esc(name), esc(self.status_definitions[name]), proof))
        note = "<p class=\"muted status-note\">%s</p>" % esc(self.args.status_note) if self.args.status_note else ""
        closing = (("No other status is in force for this %s." if self.history_of(cid)
                    else "No other status has been assigned to this %s.") % noun)
        return ("<section class=\"status\" aria-label=\"Status\"><h2>Status</h2>"
                "<p class=\"muted revision\">Revision %d of this record.</p><dl>%s</dl>"
                "<p class=\"muted\">%s</p>%s</section>"
                % (self.revision_of(cid), "".join(items), closing, note))

    def disclosure_evidence(self, evidence):
        paper, page = evidence["paper"], int(evidence["pdf_page"])
        return ("<br><q class=\"disclosure\">%s</q><br><span class=\"muted\">%s of <a href=\"%s\">%s</a>, "
                "<a class=\"disclosure-page\" href=\"%s\">page %d of the PDF</a>.</span>"
                % (esc(evidence["quote"]), esc(evidence["section"]), self.url("/papers/%s/" % paper),
                   esc(PAPERS[paper]["title"]), self.pdf_url(paper, page), page))

    def results_index(self):
        def options(values):
            return "".join("<option value=\"%s\">%s</option>" % (esc(v), esc(t)) for v, t in values)

        filters = (("paper", "Paper", [(k, p["short"]) for k, p in PAPERS.items()]),
                   ("kind", "Kind", [(k, k.title()) for k in sorted({c["kind"] for c in self.cards})]),
                   ("domain", "Domain", [(d, d.title()) for d in DOMAINS]),
                   ("question", "Question", [(slug(q), q.capitalize()) for q in QUESTIONS]),
                   ("status", "Status", [(k, k.capitalize()) for k in self.status_definitions if k in
                                         {e["status"] for c in self.cards for e in self.status_of(c["id"])}]))
        form = "".join("<label>%s <select data-filter=\"%s\"><option value=\"\">All</option>%s</select></label>"
                       % (label, key, options(values)) for key, label, values in filters)
        if self.subjects:
            form += ("<label>Subject <select data-filter=\"subject\"><option value=\"\">All</option>%s</select></label>"
                     "<label>Search titles and subjects <input type=\"search\" data-search></label>"
                     % options([(s["id"], s["name"]) for s in self.subjects]))
        items = []
        for c in self.cards:
            grid = c.get("grid") or {}
            domains = [axis(d, DOMAINS) for d in grid.get("domains", [])]
            questions = [slug(axis(q, QUESTIONS)) for q in grid.get("questions", [])]
            title = self.tex(c["id"], c["paper"], c["title"]) if c.get("title") else ""
            cells = ["<a href=\"%s\">%s · %s</a>"
                     % (self.url("/open/%s/" % cell_id(d, axis(q, QUESTIONS))), d.title(), axis(q, QUESTIONS))
                     for d in domains for q in grid.get("questions", [])]
            if cells:
                where = "Grid: " + "; ".join(cells)
            elif domains:
                where = "Grid: %s (no question named)" % ", ".join(d.title() for d in domains)
            else:
                where = "Grid: no cell"
            attributes, own = "", ""
            if c["id"] in self.titled:
                attributes = "data-subject=\"%s\" data-text=\"%s\" " % (
                    " ".join(self.titled[c["id"]]["ids"]), esc(self.search_text(c)))
                if title:
                    own = "<span class=\"muted\">Paper\u2019s heading: %s</span><br>" % title
                title = esc(self.titled[c["id"]]["title"])
                own += "<span class=\"muted\">%s</span><br>" % self.subject_links(c["id"])
            items.append("<li class=\"result-item\" data-paper=\"%s\" data-kind=\"%s\" data-domain=\"%s\" "
                         "data-question=\"%s\" %sdata-status=\"%s\"><a href=\"%s\">%s \u00b7 %s</a> <span class=\"title\">%s</span>%s "
                         "<span class=\"muted\">\u00a7%s, p.\u00a0%d</span><br>%s<span class=\"muted cells\">%s</span></li>"
                         % (c["paper"], c["kind"], " ".join(domains), " ".join(questions), attributes,
                            " ".join(e["status"] for e in self.status_of(c["id"])),
                            self.url("/results/%s/" % c["id"]), PAPERS[c["paper"]]["short"], esc(self.name_of(c)),
                            title, self.disputed_mark(c["id"]),
                            esc((c.get("section") or {}).get("number", "")), c["pdf_page"], own, where))
        by_subject = ("<p>The same results are also listed <a href=\"%s\">by subject</a>. The titles and subjects are labels of this site, not of the papers; the paper’s own heading stands beside each title.</p>"
                      % self.url("/subjects/")) if self.subjects else ""
        body = ("<p class=\"kicker\">Results</p><h1>Numbered results</h1><p>%d records: the numbered theorems, "
                "propositions, corollaries and lemmas of the two papers, and the classification. Remarks are not "
                "recorded.</p>%s%s<form class=\"filters\" hidden>%s</form>"
                "<p id=\"shown\" role=\"status\"></p><ul class=\"results\">%s</ul>"
                % (len(self.cards), by_subject, self.witness_line(), form, "".join(items)))
        self.page("/results/", "Numbered results",
                  "The %d numbered results of the two papers, filterable by paper, kind, domain, question and status%s."
                  % (len(self.cards), ", and by subject and text" if self.subjects else ""), body)

    def subjects_page(self):
        if not self.subjects:
            return
        parts = ["<p class=\"kicker\">Results</p><h1>%s</h1>" % SUBJECTS_TITLE,
                 "<p>The numbered results of the two papers under the subjects they concern. A result can stand under "
                 "several subjects. The <a href=\"%s\">list of all results</a> can be filtered and searched. The titles and subjects are labels of this site, not of the papers; the paper’s own heading stands beside each title.</p>"
                 % self.url("/results/")]
        for s in self.subjects:
            rows = "".join(
                "<li><a href=\"%s\">%s \u00b7 %s</a> <span class=\"title\">%s</span>%s "
                "<span class=\"muted\">\u00a7%s, p.\u00a0%d</span></li>"
                % (self.url("/results/%s/" % c["id"]), PAPERS[c["paper"]]["short"], esc(self.name_of(c)),
                   esc(self.titled[c["id"]]["title"]), self.disputed_mark(c["id"]),
                   esc((c.get("section") or {}).get("number", "")), c["pdf_page"])
                for c in self.cards if s["id"] in self.titled[c["id"]]["ids"])
            parts.append("<h2 id=\"%s\">%s</h2><ul class=\"results\">%s</ul>" % (s["id"], esc(s["name"]), rows))
        self.page("/subjects/", SUBJECTS_TITLE,
                  "The %d numbered results of the two papers, listed by subject." % len(self.cards), "\n".join(parts))

    def result_page(self, c):
        paper, cid = c["paper"], c["id"]
        p = PAPERS[paper]
        path = "/results/%s/" % cid
        title = self.card_title(c)
        heading = self.name_of(c)
        if c.get("title"):
            heading_html = "%s <span class=\"title\">%s</span>" % (esc(heading), self.tex(cid, paper, c["title"]))
        else:
            heading_html = esc(heading)
        statement = self.tex(cid, paper, c["statement_tex"], block=True)
        if cid in self.titled:
            heading_html += "</h1><p class=\"lede\">%s</p><p class=\"muted\">%s</p>" % (
                esc(self.titled[cid]["title"]), self.subject_links(cid))
        section = c.get("section") or {}
        parts = ["<p class=\"kicker\">%s \u00b7 %s</p><h1>%s%s" % (p["short"], esc(c["kind"]), heading_html,
                                                              "" if cid in self.titled else "</h1>"),
                 "<p><a class=\"button\" href=\"%s\">Read it on page %d</a></p>"
                 % (self.pdf_url(paper, c["pdf_page"]), c["pdf_page"]),
                 "<section class=\"statement\" aria-label=\"Statement as printed\">%s</section>" % statement,
                 "<p class=\"muted printed-note\">%s</p>" % esc(PRINTED_NOTE),
                 "<p class=\"muted\">Statement and hypotheses as printed in <a href=\"%s\">%s</a>, \u00a7%s %s.</p>"
                 % (self.url("/papers/%s/" % paper), esc(p["title"]), esc(section.get("number", "")),
                    self.tex(cid, paper, section.get("title", "")))]
        plain = self.plain_block(c)
        if plain:  # directly above the formal statement
            parts.insert(2, plain)
        disputed = self.disputed_block(cid)
        if disputed:  # before the statement
            parts.insert(1, disputed)
        if c.get("proof_pointer"):
            parts.append("<h2>Proof</h2><p>%s</p>" % self.tex(cid, paper, c["proof_pointer"]))
            if c.get("proof_place"):
                parts.append("<p class=\"muted\">%s</p>" % esc(c["proof_place"]))
        grid = c.get("grid") or {}
        links = []
        for d in grid.get("domains", []):
            for q in grid.get("questions", []):
                d2, q2 = axis(d, DOMAINS), axis(q, QUESTIONS)
                links.append("<li><a href=\"%s\">%s \u00b7 %s</a></li>"
                             % (self.url("/open/%s/" % cell_id(d2, q2)), d2.title(), q2))
        if links:
            parts.append("<h2>Grid cell</h2><ul>%s</ul>" % "".join(links))
        elif grid.get("domains"):
            parts.append("<h2>Grid</h2><p>Domains: %s. <a href=\"%s\">See the grid</a>.</p>"
                         % (", ".join(grid["domains"]), self.url("/open/")))
        parts.append(self.status_block(cid))
        history = self.history_block(
            cid, lambda content: self.tex(cid, paper, content.get("statement_tex", ""), block=True))
        if history:
            parts.append(history)
        parts.append(self.scripts_block(c))
        if cid in self.routes:
            parts.append(self.route_blocks(cid))
        if cid in self.bearing:
            parts.append(self.bearing_block(cid))
        if cid in self.witnesses_at:
            parts.append(self.witnesses_used(cid))
        cite_text = "%s, \u201c%s\u201d, %s, p. %d, Zenodo, %s. doi:%s. %s" % (
            AUTHOR, p["title"], heading, c["pdf_page"], p["date"][:4], p["doi"], self.abs_url(path))
        parts.append("<h2 id=\"cite\">How to cite</h2><pre class=\"copy wraptext\" tabindex=\"0\"><code>%s</code></pre>"
                     "<pre class=\"copy\" tabindex=\"0\"><code>%s</code></pre>" % (esc(cite_text), esc(self.bibtex(paper))))
        parts.append(self.report_link(cid, "result"))
        order = [x for x in self.cards if x["paper"] == paper]
        at = [x["id"] for x in order].index(cid)
        near = []
        for offset, label, rel in ((-1, "Previous result", "prev"), (1, "Next result", "next")):
            if 0 <= at + offset < len(order):
                other = order[at + offset]
                near.append("<a class=\"button ghost\" rel=\"%s\" href=\"%s\">%s: %s</a>"
                            % (rel, self.url("/results/%s/" % other["id"]), label, esc(self.name_of(other))))
        parts.append("<nav class=\"pager\" aria-label=\"Results in printed order\">%s</nav>" % "".join(near))
        parts.append("<details><summary>LaTeX source of the statement (citations as reference numbers)</summary><pre class=\"copy wraptext\" tabindex=\"0\">"
                     "<code>%s</code></pre></details><p><a href=\"%s\">This record as JSON</a></p>"
                     % (esc(self.public(c["statement_tex"], paper, cid)), self.url(path + "card.json")))
        part = {"@type": "CreativeWork", "@id": self.abs_url(path) + "#result", "identifier": cid,
                "name": heading + (" (%s)" % title if title else ""), "position": str(c["number"]),
                "url": self.abs_url(path)}
        if cid in self.titled:  # searched by the descriptive title; the paper's heading stays beside it
            part.update(alternateName=part["name"], name=self.titled[cid]["title"],
                        keywords=self.subject_names(cid))
        ld = self.article(paper)
        ld["hasPart"] = part
        ld["about"] = {"@id": part["@id"]}
        shown = self.shown_title(c)
        page_title = "%s%s \u00b7 %s" % (heading, ": " + shown if shown else "", p["short"])
        self.page(path, page_title, self.description_of(c), "\n".join(parts), ld)
        record = self.card_record(c)
        if cid in self.titled:  # words of this site, set apart from the fields of the record
            record["site"] = {"descriptive_title": self.titled[cid]["title"], "subjects": self.subject_names(cid)}
        self.files["results/%s/card.json" % cid] = self.dump(record)

    @staticmethod
    def table_parts(row):
        """The parts of one cell of Table 10, in the paper's order and under the paper's labels."""
        out = []
        for key, label in (("positive", "Positive"), ("obstruction", "Obstruction"), ("open_question", "Open")):
            if row and row.get(key):
                out.append((label, re.sub(r"^%s:\s*" % label, "", row[key])))
        return out

    def open_pages(self):
        answers = {}
        path = self.story_dir / "answers.json"
        if path.is_file():
            answers = json.loads(path.read_text(encoding="utf-8"))
        items = []
        for d in DOMAINS:
            for q in QUESTIONS:
                cid = cell_id(d, q)
                owner = "open/" + cid
                row, row3 = self.table10.get(cid), self.table3.get(cid)
                name = "%s \u00b7 %s" % (d.title(), q)
                parts = ["<p class=\"kicker\">Open questions</p><h1>%s</h1>" % esc(name)]
                guide = (row or row3 or {}).get("guiding_question")
                if guide:
                    parts.append("<p class=\"lede\">%s</p>" % self.tex(owner, "uts", guide))
                question = (row or {}).get("open_question") or ""
                for label, text in self.table_parts(row):
                    parts.append("<h2>%s</h2>%s" % (label, self.tex(owner, "uts", text, block=True, named=True)))
                if row:
                    parts.append("<p class=\"muted\">Table %s of the paper, <a href=\"%s\">UTS, page %d</a></p>"
                                 % (esc(self.open.get("table_number", "10")),
                                    self.pdf_url("uts", row["pdf_page"]), row["pdf_page"]))
                if not question:
                    parts.append("<p>No open question is recorded for this cell.</p>")
                if answers.get(cid):
                    parts.append("<h2>What would count as an answer</h2><div>%s</div>" % answers[cid])
                if row3 and row3.get("open_question"):
                    parts.append("<h2>Earlier in the paper: the classification table</h2><p>%s</p><p>%s</p>"
                                 % (self.tex(owner, "uts", row3.get("finding", ""), named=True),
                                    self.tex(owner, "uts", row3["open_question"], named=True)))
                cards = self.cell_cards(d, q)
                if cards:
                    parts.append("<h2>Results in this cell</h2><ul>%s</ul>" % "".join(
                        "<li><a href=\"%s\">%s \u00b7 %s</a></li>" % (self.url("/results/%s/" % c["id"]),
                                                               PAPERS[c["paper"]]["short"], esc(self.name_of(c)))
                        for c in cards))
                if cid in self.bearing:
                    parts.append(self.bearing_block(cid))
                parts.append("<p class=\"actions\"><a class=\"button ghost\" href=\"%s\">All cells</a> "
                             "<a class=\"button ghost\" href=\"%s\">How to contribute</a></p>"
                             % (self.url("/open/"), self.url("/contribute/")))
                desc = "%s of the %s grid: %s" % (name, FRAMEWORK,
                                                  texhtml.title_text(guide or "no guiding question recorded",
                                                                     self.refs["uts"]))
                self.page("/open/%s/" % cid, "%s: open questions" % name, cut(desc),
                          "\n".join(parts))
                items.append("<li><a href=\"%s\">%s</a>%s%s</li>" % (
                    self.url("/open/%s/" % cid), esc(name),
                    "".join("<div class=\"part\"><strong>%s:</strong> %s</div>"
                            % (label, self.tex(owner, "uts", text, block=True, named=True))
                            for label, text in self.table_parts(row)), self.bearing_block(cid, "h3")))
        body = ("<p class=\"kicker\">Open questions</p><h1>What the paper leaves open</h1>%s<ul class=\"open\">%s</ul>"
                % (self.grid_html(), "".join(items)))
        self.page("/open/", "Open questions",
                  "The open questions of the Unrestricted Tidal Sky, cell by cell: three domains and three questions.", body)

    # ---- machine-readable layer --------------------------------------------
    @staticmethod
    def dump(data):
        return json.dumps(data, ensure_ascii=False, indent=1, sort_keys=True) + "\n"

    def card_record(self, c):
        out = self.public({k: v for k, v in c.items() if k != "match_evidence"}, c["paper"], c["id"])
        out["cites"] = [self.ref_number(c["paper"], k, c["id"]) for k in c.get("cites", [])]
        out["scripts"] = self.script_records(c)
        if c["id"] in self.plain:
            out["plain"] = self.plain[c["id"]]
        if c["id"] in self.routes:  # as recorded, citation keys as printed reference numbers
            out["routes"] = self.public(self.routes[c["id"]], "letter", c["id"])
        out.update({"url": self.abs_url("/results/%s/" % c["id"]),
                    "card_url": self.abs_url("/results/%s/card.json" % c["id"]),
                    "pdf_url": self.pdf_url(c["paper"], c["pdf_page"]), "doi": PAPERS[c["paper"]]["doi"],
                    "status": self.status_of(c["id"]),
                    "revision": self.revision_of(c["id"]),
                    "history": self.history_of(c["id"]),
                    "earlier_revisions": self.earlier_revisions(c),
                    "macros": {m: self.macros[c["paper"]][m] for m in c.get("macros_used", [])
                               if m in self.macros[c["paper"]]}})
        return out

    def route_lines(self, cid):
        """The formal steps of a result of the Letter, by name, for llms-full.txt."""
        route = self.routes.get(cid)
        if route is None:
            return []
        out, argument = [""], route.get("formal_steps_of_the_argument")
        def named(steps):
            lines = []
            for module, group in by_module(steps):
                lines.append("%s: %s" % (module, self.words_of_module(module)))
                lines += ["- " + s["declaration"] for s in group]
            return lines

        if argument:
            out += [argument["note"]] + named(argument["steps"])
        if route["formal_steps"]:
            out += ["Formal proofs of steps (Lean 4):"] + named(route["formal_steps"])
        elif not argument:
            out.append(NO_FORMAL)
        return out

    def machine_files(self):
        opens = []
        for d in DOMAINS:
            for q in QUESTIONS:
                cid = cell_id(d, q)
                row = self.table10.get(cid) or {}
                opens.append({"cell": cid, "domain": d, "question": q, "url": self.abs_url("/open/%s/" % cid),
                              "guiding_question": row.get("guiding_question"),
                              "open_question_tex": row.get("open_question"), "positive_tex": row.get("positive"),
                              "obstruction_tex": row.get("obstruction"), "pdf_page": row.get("pdf_page")})
        steps = self.method.get("six_steps") or self.method.get("steps") or []
        results = [self.card_record(c) for c in self.cards]
        for record in results:
            if record["id"] in self.titled:
                record["descriptive_title"] = self.titled[record["id"]]["title"]
                record["subjects"] = self.subject_names(record["id"])
        atlas = {
            "name": SITE_NAME, "framework": FRAMEWORK, "url": self.abs_url("/"), "licence": LICENCE,
            "author": {"name": AUTHOR, "orcid": ORCID},
            "papers": [dict(id=k, title=p["title"], doi=p["doi"], date=p["date"], pdf_url=self.pdf_url(k),
                            url=self.abs_url("/papers/%s/" % k)) for k, p in PAPERS.items()],
            "method": {"url": self.abs_url("/method/"), "record": self.public(self.method, "uts", "atlas.json")},
            "results": results,
            "checks": [dict(self.public(s, "uts", "atlas.json"), url=self.abs_url("/checks/") + "#check-" + s["id"])
                       for s in self.checks],
            "open_questions": self.public(opens, "uts", "atlas.json"),
            "contributions": [self.contribution_record(e) for e in self.contributions],
            "witnesses": [self.witness_record(e) for e in self.witnesses],
            "repository": {"url": self.repo_url,
                           "deposited_calculations": self.repo_url + "/tree/main/checks/uts-supplement",
                           "lean_package_of_the_letter": self.repo_url + "/tree/main/formal/letter",
                           "how_to_run_the_checks": self.repo_url + "/blob/main/README.md#run-the-checks",
                           "issues": self.repo_url + "/issues/new/choose",
                           "contributing": self.repo_url + "/blob/main/CONTRIBUTING.md",
                           "governance": self.repo_url + "/blob/main/GOVERNANCE.md"}}
        if self.subjects:
            atlas["subjects"] = [dict(s, results=[c["id"] for c in self.cards
                                                  if s["id"] in self.titled[c["id"]]["ids"]])
                                 for s in self.subjects]
        self.files["atlas.json"] = self.dump(atlas)
        links = [("/method/", "Method", "six steps, three domains and three questions"),
                 ("/results/", "Results", "%d numbered results with statements, pages and status" % len(self.cards)),
                 ("/open/", "Open questions", "what the paper leaves open, cell by cell"),
                 ("/checks/", "Checks", "%d deposited scripts, what each reproduces and how its run ended"
                  % len(self.checks)),
                 ("/papers/", "Papers", "the two papers, DOIs and how to cite"),
                 ("/contribute/", "Contribute", "admission by a replayable check with a must-fail control"),
                 ("/contributions/", REGISTER, "admitted records from contributors: %d" % len(self.contributions)),
                 ("/about/", "About", "the author and how the work was made"),
                 ("/atlas.json", "Catalogue (JSON)", "all results, open questions and the method"),
                 ("/llms-full.txt", "Full text", "every statement and open question as plain text")]
        if self.witnesses:
            links.insert(4, ("/witnesses/", WITNESSES, "%d concrete examples of the two papers, each with the "
                             "paper\u2019s own sentences" % len(self.witnesses)))
        if self.subjects:
            links.insert(2, ("/subjects/", SUBJECTS_TITLE, "the numbered results listed under the subjects they concern"))
        occurring = {e["status"] for c in self.cards for e in self.status_of(c["id"])}
        stated = " ".join("%s: %s" % (k, v) for k, v in self.status_definitions.items() if k in occurring)
        licence = ("Text, records and figures: CC BY 4.0 (%s). Code: MIT. The papers keep the terms of their "
                   "Zenodo records." % CC_BY)
        extra = []
        if self.guide_index:
            extra = ["## Guide (plain-language chapters)", ""] + [
                "- [%s](%s): %s" % (self.plain_title(x), self.abs_url(x["path"]), self.plain_description(x))
                for x in [self.guide_index] + self.chapters]
        if self.faq:
            extra = extra or ["## Questions and answers", ""]
            extra.append("- [%s](%s): %s" % (self.plain_title(self.faq), self.abs_url("/faq/"),
                                             self.plain_description(self.faq)))
        extra = "\n".join(extra) + "\n\n" if extra else ""
        listed = ["- [%s](%s): %s. Credit: %s"
                  % (one_line(r["title"]).replace("[", "(").replace("]", ")"), r["url"], one_line(r["kind"]),
                     one_line(r["credit_line"])) for r in map(self.contribution_record, self.contributions)]
        extra += "## %s\n\n%s\n\n" % (REGISTER, "\n".join(listed) or NONE_ADMITTED)
        extra = "## Repository, checks and how to object\n\n%s\n\n" % "\n".join(self.repository_lines()) + extra
        if self.subjects:  # directly under the list of pages
            lines = ["- %s: %s" % (s["name"], ", ".join(
                "[%s %s](%s)" % (PAPERS[c["paper"]]["short"], self.name_of(c),
                                 self.abs_url("/results/%s/" % c["id"]))
                for c in self.cards if s["id"] in self.titled[c["id"]]["ids"])) for s in self.subjects]
            extra = "## %s\n\n%s\n\n" % (SUBJECTS_TITLE, "\n".join(lines)) + extra
        self.files["llms.txt"] = ("# %s\n\n> %s\n\nBy %s (ORCID %s). Public workbench: %s\n\n%s\n\n## Pages\n\n%s\n\n%s"
                                  "## Papers\n\n%s\n\n## Status of the results\n\n%s\n\n## Licence\n\n%s\n") % (
            FRAMEWORK, self.summary, AUTHOR, ORCID, SITE_NAME, self.pitch,
            "\n".join("- [%s](%s): %s" % (n, self.abs_url(u), d) for u, n, d in links), extra,
            "\n".join("- [%s](%s): doi:%s" % (p["title"], self.pdf_url(k), p["doi"]) for k, p in PAPERS.items()),
            stated, licence)
        out = ["# %s: all statements and open questions" % FRAMEWORK, "",
               self.pitch, "",
               "Math is LaTeX. Custom macros:"]
        seen = set()
        for c in self.cards:
            for m in c.get("macros_used", []):
                if m in self.macros[c["paper"]] and m not in seen:
                    seen.add(m)
                    out.append("  %s = %s" % (m, self.macros[c["paper"]][m]))
        used_math = [(paper, tex) for (_, tex, _), paper in zip(self.math, self.math_paper)]
        for paper, tex in used_math:  # macros that only the guide or the plain words use
            for m in sorted(self.macros[paper]):
                if m not in seen and (self.guide_texts or self.faq_text or self.plain or self.contributions or self.witnesses) and re.search(re.escape(m) + r"(?![a-zA-Z])", tex):
                    seen.add(m)
                    out.append("  %s = %s" % (m, self.macros[paper][m]))
        for c in self.cards:
            p = PAPERS[c["paper"]]
            title = self.card_title(c)
            out += ["", "## %s \u2014 %s %s%s" % (c["id"], p["short"], self.name_of(c), ": " + title if title else "")]
            out += ["Status: disputed (an objection is open: %s)" % e["evidence"]["issue_id"]
                    for e in self.open_disputes(c["id"])]
            if c["id"] in self.titled:
                out += ["Title: " + self.titled[c["id"]]["title"],
                        "Subjects: " + "; ".join(self.subject_names(c["id"]))]
            out += ["Page %d, doi:%s, %s" % (c["pdf_page"], p["doi"], self.abs_url("/results/%s/" % c["id"])), ""]
            if c["id"] in self.plain:
                out += ["In plain words: " + self.plain[c["id"]], ""]
            out += [self.readable(c["statement_tex"], c["paper"], c["id"])]
            out += self.route_lines(c["id"])
        out += ["", "# Open questions (UTS Table %s)" % self.open.get("table_number", "10")]
        for o in opens:
            row = self.table10.get(o["cell"])
            if row:
                out += ["", "## %s (page %s, doi:%s)" % (o["cell"], o["pdf_page"], PAPERS["uts"]["doi"])]
                out += ["%s: %s" % (label, self.readable(text, "uts", o["cell"]))
                        for label, text in self.table_parts(row)]
        out += ["", "# The six steps"] + [
            "%d. %s" % (i + 1, self.readable(s["tex"] if isinstance(s, dict) else s, "uts", "method/step-%d" % (i + 1)))
            for i, s in enumerate(steps)]
        out += self.witness_text()
        out += self.register_text()
        out += ["", "# Repository, checks and how to object", ""] + self.repository_lines()
        if self.guide_texts:  # last, so that a chapter heading never precedes a section of the records
            out += ["", "# Guide (plain-language chapters)", "", self.notice_plain()]
            for item, text in self.guide_texts:
                out += ["", "## %s" % self.plain_title(item), self.abs_url(item["path"]), "", text]
        if self.faq_text:
            noted, text = self.faq_text
            out += ["", "# Questions and answers", self.abs_url("/faq/")]
            out += ["", self.notice_plain()] if noted else []
            out += ["", text]
        self.files["llms-full.txt"] = "\n".join(out) + "\n"
        lastmod = "<lastmod>%s</lastmod>" % esc(self.args.date) if self.args.date else ""
        self.files["sitemap.xml"] = ("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n"
                                     "<urlset xmlns=\"http://www.sitemaps.org/schemas/sitemap/0.9\">\n%s\n</urlset>\n"
                                     % "\n".join("<url><loc>%s</loc>%s</url>" % (esc(self.abs_url(p)), lastmod)
                                                 for p in sorted(self.pages)))
        self.files["robots.txt"] = "User-agent: *\nAllow: /\n\nSitemap: %s\n" % self.abs_url("/sitemap.xml")
        self.files["_headers"] = ("/*\n  X-Content-Type-Options: nosniff\n"
                                  "  Referrer-Policy: strict-origin-when-cross-origin\n  X-Frame-Options: DENY\n"
                                  "  Permissions-Policy: camera=(), microphone=(), geolocation=()\n"
                                  "  Content-Security-Policy: %s\n" % CSP)

    def static_files(self):
        for name in ("style.css", "site.js", "sky.js", "favicon.svg", "card.png"):
            self.files["assets/" + name] = self.assets / name
        for fig in sorted((self.assets / "figures").glob("fig-*.png")):
            self.files["assets/figures/" + fig.name] = fig
        katex = self.assets / "vendor/katex"
        css = (katex / "katex.min.css").read_text(encoding="utf-8")
        # Only the woff2 fonts are shipped.
        css = re.sub(r",url\([^)]*\.(?:woff|ttf)\)\s*format\([\"'][a-z]+[\"']\)", "", css)
        self.files["assets/katex/katex.min.css"] = css
        self.files["assets/katex/NOTICE-KaTeX.txt"] = katex / "NOTICE-KaTeX.txt"
        for font in sorted((katex / "fonts").glob("*.woff2")):
            self.files["assets/katex/fonts/" + font.name] = font

    # ---- writing -------------------------------------------------------------
    def report_dir(self, out):
        return Path(self.args.report).resolve() if self.args.report else out.parent / "site-build-report"

    def built_here(self, out):
        """True if the report directory records that this generator made --out."""
        report = self.report_dir(out)
        marker = report / MARKER
        return marker.is_file() and os.path.relpath(str(out), str(report)) in marker.read_text(
            encoding="utf-8").splitlines()

    def write_report(self, out, built):
        report = self.report_dir(out)
        report.mkdir(parents=True, exist_ok=True)
        for name, data in (("MATH-RENDER.json", self.math_report), ("story-claims.json", self.dump(self.claims))):
            self.target(report, name).write_text(data, encoding="utf-8")
        if built and not self.built_here(out):
            marker = self.target(report, MARKER)
            old = marker.read_text(encoding="utf-8") if marker.is_file() else ""
            marker.write_text(old + os.path.relpath(str(out), str(report)) + "\n", encoding="utf-8")

    @staticmethod
    def own_output(out):
        """True if --out is recognisably an earlier build, so that a fresh --report directory is enough."""
        try:
            atlas = json.loads((out / "atlas.json").read_text(encoding="utf-8"))
            ours = atlas["name"] == SITE_NAME and atlas["framework"] == FRAMEWORK
        except (OSError, ValueError, KeyError, TypeError):
            return False
        # Writing removes unknown files: never accept a tree with hidden entries (a repository, for example).
        return (ours and all((out / n).is_file() for n in ("index.html", "llms.txt", "sitemap.xml", "_headers"))
                and not any(out.rglob(".*")))

    def check_out(self):
        out = Path(self.args.out).resolve()
        report = self.report_dir(out)
        for other in (out, Path(self.args.records).resolve(), self.story_dir, self.assets, TOOLS):
            if report == other or other in report.parents or report in other.parents:
                raise BuildError("--report overlaps another directory: %s" % other)
        records = Path(self.args.records).resolve()
        for other in (records, records.parent / "contributions", self.story_dir, self.assets, TOOLS):
            if out == other or out in other.parents or other in out.parents:
                raise BuildError("--out overlaps an input directory: %s" % other)
        if out.exists():
            if not out.is_dir():
                raise BuildError("--out is not a directory")
            if any(out.iterdir()) and not ((out / MARKER).is_file() or self.built_here(out) or self.own_output(out)):
                raise BuildError("--out is not empty and was not made by this generator")
            for root, dirs, files in os.walk(str(out)):
                for n in dirs + files:
                    if os.path.islink(os.path.join(root, n)):
                        raise BuildError("symbolic link inside --out: %s" % n)
        return out

    def target(self, out, rel):
        path = (out / rel).resolve()
        if out not in path.parents:
            raise BuildError("refusing to write outside --out: %s" % rel)
        path.parent.mkdir(parents=True, exist_ok=True)
        return path

    def write(self, out):
        out.mkdir(parents=True, exist_ok=True)
        for rel, content in sorted(self.files.items()):
            path = self.target(out, rel)
            if isinstance(content, Path):
                path.write_bytes(content.read_bytes())
            elif rel.endswith((".html", ".txt", ".json", ".xml")):
                path.write_text(self.fill_math(content), encoding="utf-8")
            else:
                path.write_text(content, encoding="utf-8")
        for root, dirs, files in os.walk(str(out), topdown=False):
            for n in files:
                full = Path(root) / n
                if full.relative_to(out).as_posix() not in self.files:
                    full.unlink()
            for n in dirs:
                if not os.listdir(os.path.join(root, n)):
                    os.rmdir(os.path.join(root, n))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    repo = TOOLS.parent
    ap.add_argument("--records", default=str(repo / "records"))
    ap.add_argument("--story", default=str(repo / "story"))
    ap.add_argument("--out", default=str(repo / "site"))
    ap.add_argument("--report", default="", help="directory for build reports (default: <out>/../site-build-report)")
    ap.add_argument("--status-note", default="", help="text shown in the status block of every result page")
    ap.add_argument("--assets", default=str(repo / "site-src/assets"))
    ap.add_argument("--base-url", default="https://relativityatlas.org")
    ap.add_argument("--date", default="", help="build date YYYY-MM-DD (the only date in the output)")
    ap.add_argument("--repo-url", default=DEFAULT_REPO_URL, help="public repository, e.g. https://github.com/<owner>/<name>")
    ap.add_argument("--issue-template", default="problem-with-a-result.yml")
    ap.add_argument("--issue-field", default="result_id")
    ap.add_argument("--node", default="node")
    ap.add_argument("--allow-math-errors", action="store_true",
                    help="write the site despite math errors or unknown TeX commands")
    args = ap.parse_args(argv)
    if args.date and not re.match(r"^\d{4}-\d{2}-\d{2}$", args.date):
        ap.error("--date must be YYYY-MM-DD")
    try:
        site = Site(args)
        out = site.check_out()
        site.build_pages()
        site.machine_files()
        site.static_files()
        site.render_math()
        report = site.report()
        math_bad = report["error_count"] or report["unknown_commands"]
        ref_bad = report["unresolved"]
        failed = bool(ref_bad) or bool(math_bad and not args.allow_math_errors)
        site.math_report = site.dump(report).replace("\x00", "")
        if not failed:
            site.write(out)
        site.write_report(out, not failed)
    except (BuildError, KeyError, ValueError, OSError) as exc:
        print("BUILD ERROR: %s: %s" % (type(exc).__name__, exc), file=sys.stderr)
        return 2
    print("%s: %d cards, %d pages, %d math items, %d math errors, %d unknown commands, %d unresolved"
          % ("FAILED" if failed else "built", len(site.cards), len(site.pages) + 1, report["math_items"],
             report["error_count"], len(report["unknown_commands"]), len(ref_bad)))
    for u in ref_bad[:40]:
        print("  unresolved %s %s in %s" % (u["kind"], u["key"], u["where"]))
    for k, v in report["unknown_commands"].items():
        print("  unknown %s in %s" % (k, ", ".join(v[:5])))
    for owner, entry in report["cards"].items():
        for e in entry["errors"][:3]:
            print("  math error in %s: %s" % (owner, e["error"][:200]))
    for w in site.warnings:
        print("  warning: " + w)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
