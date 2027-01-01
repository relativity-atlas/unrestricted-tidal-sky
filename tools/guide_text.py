"""Text helpers for the guide, the questions page and the plain-words lines (used by build_site.py).

Nothing here renders math or writes files.
"""
import html
import re

HEADER_KEYS = ("title", "description", "order", "paper", "sections", "pages")
MATH_RX = re.compile(r"\\\[(.+?)\\\]|\\\((.+?)\\\)", re.S)
INLINE_RX = re.compile(r"\\\((.+?)\\\)|(?<![\\$])\$([^$\n]+)\$", re.S)
COMMENT_RX = re.compile(r"<!--.*?-->", re.S)
ATTR_RX = re.compile(r"([^\s\"'=<>/]+)(?:\s*=\s*(?:\"([^\"]*)\"|'([^']*)'|([^\s\"'=<>`]+)))?")
BLOCK_TAGS = "address|article|aside|blockquote|br|caption|div|dl|dt|dd|figure|figcaption|footer|header|hr|li|nav|ol|p|pre|section|table|tbody|thead|tr|ul"


def header(text):
    """(meta, body): the leading comment block of a fragment and what follows it, comments removed."""
    meta = {}
    m = re.match(r"\s*<!--(.*?)-->", text, re.S)
    if m:
        for line in m.group(1).split("\n"):
            key, _, value = line.partition(":")
            if key.strip() in HEADER_KEYS:
                meta[key.strip()] = value.strip()
        text = text[m.end():]
    return meta, COMMENT_RX.sub("", text)


def attributes(tag):
    """{name: value} of one opening tag."""
    inner = re.sub(r"^<\w+|/?>$", "", tag)
    out = {}
    for m in ATTR_RX.finditer(inner):
        value = next((g for g in m.groups()[1:] if g is not None), "")
        out[m.group(1).lower()] = html.unescape(value)
    return out


def tag_with(attrs, name):
    return "<%s %s>" % (name, " ".join('%s="%s"' % (k, html.escape(v, quote=True)) for k, v in attrs.items()))


def closing(text, start, name):
    """(start of the closing tag, index after it) of the element <name> whose opening tag ends at start."""
    depth = 1
    for t in re.finditer(r"<(/?)%s\b[^>]*>" % name, text[start:]):
        depth += -1 if t.group(1) else 1
        if depth == 0:
            return start + t.start(), start + t.end()
    return None


def with_class(text, name):
    """(opening match, inner start, inner end, end) for each element carrying the class `name`."""
    for m in re.finditer(r"<([a-zA-Z][\w-]*)\b[^>]*>", text):
        if name in attributes(m.group(0)).get("class", "").split():
            found = closing(text, m.end(), m.group(1))
            if found:
                yield m, m.end(), found[0], found[1]


def text_of(fragment, one_line=False):
    """Plain text of a piece of HTML. Math stays TeX: \\(..\\) inline, \\[..\\] on lines of their own."""
    math = []

    def hold(m):
        display = m.group(1) is not None
        body = html.unescape(m.group(1) if display else m.group(2))
        body = "\n".join(x.strip() for x in body.split("\n") if x.strip())
        math.append("\n\\[\n%s\n\\]\n" % body if display and not one_line
                    else "\\[%s\\]" % body if display else "\\(%s\\)" % body.replace("\n", " "))
        return "\x01%d\x01" % (len(math) - 1)

    t = MATH_RX.sub(hold, COMMENT_RX.sub("", fragment))
    t = re.sub(r"\s+", " ", t)
    t = re.sub(r"<h[1-6]\b[^>]*>", "\n\n### ", t)
    t = re.sub(r"</h[1-6]>", "\n", t)
    t = re.sub(r"<li\b[^>]*>", "\n- ", t)
    t = re.sub(r"</?(?:%s)\b[^>]*>" % BLOCK_TAGS, "\n", t)
    t = re.sub(r"</t[dh]>", " ", t)
    t = html.unescape(re.sub(r"<[^>]*>", "", t))
    t = re.sub(r"[ \t]+", " ", t)
    t = re.sub(r" *\n *", "\n", t)
    t = re.sub(r"\x01(\d+)\x01", lambda m: math[int(m.group(1))], t)
    if one_line:
        return " ".join(t.split())
    return re.sub(r"\n{2,}(?=\\\])", "\n", re.sub(r"\n{3,}", "\n\n", t)).strip()


SENTENCE_RX = re.compile(r"""(?P<skip><!--.*?-->|\\\[.+?\\\]|\\\(.+?\\\))|(?P<tag></?([a-zA-Z][\w-]*)\b[^>]*>)
                         |(?P<open>[(\[])|(?P<close>[)\]])|(?P<stop>[.?!][\u201d\u2019"']*(?=\s|<|$))""", re.S | re.X)


def sentence_end(text, start):
    """Where the sentence running at `start` ends; `start` itself if its block ends without a final stop."""
    depth = 0
    for m in SENTENCE_RX.finditer(text, start):
        if m.group("tag") and re.fullmatch(BLOCK_TAGS + "|h[1-6]|t[dh]", m.group(3).lower()):
            break
        if m.group("open"):
            depth += 1
        elif m.group("close"):
            depth -= 1
        elif m.group("stop") and depth <= 0:
            return m.end()
    return start


def marked(text, label_of):
    """The fragment with " [label]" after each sentence marked with data-ref; label_of(key) may return None."""
    inserts = []
    for m in re.finditer(r"<span\b[^>]*\bdata-ref\s*=[^>]*>", text):
        label = label_of(attributes(m.group(0)).get("data-ref", ""))
        found = closing(text, m.end(), "span")
        if label is None or found is None:
            continue
        inner = text_of(text[m.end():found[0]], one_line=True)
        complete = re.search(r"[.?!][)\u201d\u2019\"']*$", inner)
        inserts.append((found[1] if complete else sentence_end(text, found[1]), " [%s]" % label))
    for pos, piece in reversed(sorted(inserts, key=lambda x: x[0])):
        text = text[:pos] + piece + text[pos:]
    return text


def questions(body):
    """The <section class="qa"> blocks of the questions page: (opening tag span, h2 match, question, answer)."""
    out = []
    for m, start, end, _ in with_class(body, "qa"):
        if m.group(1) != "section":
            continue
        inner = body[start:end]
        h = re.search(r"<h2\b[^>]*>(.*?)</h2>", inner, re.S)
        out.append({"open": (m.start(), m.end()), "attrs": attributes(m.group(0)),
                    "question": h.group(1) if h else "", "answer": inner[h.end():] if h else inner})
    return out
