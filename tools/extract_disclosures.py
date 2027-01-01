#!/usr/bin/env python3
"""Write records/disclosures.json: page and checking sentence of each paper's AI Use Disclosure.

    /usr/bin/python3 tools/extract_disclosures.py --uts UTS.pdf --letter LETTER.pdf

Each TeX source is expected next to its PDF, with the same name. Run once; the site builder reads only the
committed records. Needs pdftotext and pdfinfo. Any doubt is an error.
"""
import argparse
import json
import re
import subprocess
import sys
import unicodedata
from pathlib import Path

sys.dont_write_bytecode = True
REPO = Path(__file__).resolve().parent.parent
HEADING = "AI Use Disclosure"


def fail(message):
    sys.exit("extract_disclosures: " + message)


def squash(text):
    """Text without line breaks, spaces and hyphens; ligatures resolved."""
    return re.sub(r"[\s\-\u00ad\u2010\u2011]+", "", unicodedata.normalize("NFKC", text))


def sentence_from_tex(tex):
    parts = re.split(r"\\section\*\{%s\}" % HEADING, tex)
    if len(parts) != 2:
        fail("expected exactly one disclosure section in the TeX source")
    body = re.split(r"\\(?:section|appendix|clearpage|bibliography|begin\{acknowledg)", parts[1])[0]
    body = re.sub(r"(?<!\\)%.*", "", body)
    found = re.findall(r"The results were checked.*?\.(?=\s|$)", " ".join(body.split()))
    if len(found) != 1:
        fail("expected exactly one sentence beginning 'The results were checked'")
    plain = " ".join(re.sub(r"~|\\[,; ]", " ", found[0]).split())
    if re.search(r"[\\{}$~]", plain):
        fail("TeX left in the sentence: " + plain)
    return plain


def pdf_page(pdf, sentence):
    info = subprocess.run(["pdfinfo", str(pdf)], capture_output=True, text=True, check=True).stdout
    pages = int(re.search(r"^Pages:\s+(\d+)", info, re.M).group(1))
    hits = []
    for n in range(1, pages + 1):
        text = subprocess.run(["pdftotext", "-f", str(n), "-l", str(n), "-enc", "UTF-8", str(pdf), "-"],
                              capture_output=True, text=True, check=True).stdout
        text = unicodedata.normalize("NFKC", text)
        heading = re.search(r"(?im)^\s*%s\s*$" % HEADING, text)
        if heading and "Claude models up to" in " ".join(text.split()) and squash(sentence) in squash(text):
            hits.append(n)
    if len(hits) != 1:
        fail("expected the disclosure and its sentence on exactly one page, found %s" % hits)
    return hits[0]


def main():
    ap = argparse.ArgumentParser(description="Extract the disclosure page and sentence of both papers.")
    ap.add_argument("--uts", required=True)
    ap.add_argument("--letter", required=True)
    ap.add_argument("--out", default=str(REPO / "records" / "disclosures.json"))
    args = ap.parse_args()
    out = {}
    for paper in ("uts", "letter"):
        pdf = Path(getattr(args, paper))
        quote = sentence_from_tex(pdf.with_suffix(".tex").read_text(encoding="utf-8"))
        out[paper] = {"paper": paper, "section": HEADING, "pdf_page": pdf_page(pdf, quote), "quote": quote}
    text = json.dumps(out, ensure_ascii=False, indent=1, sort_keys=True) + "\n"
    if re.search(r"/(Users|home|private)/\w", text):
        fail("a local path would enter the record")
    Path(args.out).write_text(text, encoding="utf-8")
    for paper, entry in out.items():
        print("%s: page %d: %s" % (paper, entry["pdf_page"], entry["quote"]))


if __name__ == "__main__":
    main()
