"""Small TeX (text mode) to HTML converter for statements and captions.

Math is not rendered here: each math piece is queued and replaced by a
placeholder, so that one node call can render everything afterwards.
Every command that is not known is recorded and shown verbatim.
"""
import html
import re
import unicodedata

PH = "\x00M%d\x00"
PH_RE = re.compile("\x00M(\\d+)\x00")
DISPLAY_ENVS = ("equation", "equation*", "align", "align*", "gather", "gather*",
                "multline", "multline*", "eqnarray", "eqnarray*")
ACCENTS = {"'": "\u0301", "`": "\u0300", "^": "\u0302", '"': "\u0308", "~": "\u0303",
           "=": "\u0304", ".": "\u0307", "c": "\u0327", "v": "\u030c", "u": "\u0306",
           "H": "\u030b", "k": "\u0328", "r": "\u030a"}
SYMBOLS = {"S": "\u00a7", "P": "\u00b6", "ldots": "\u2026", "dots": "\u2026",
           "textendash": "\u2013", "textemdash": "\u2014", "o": "\u00f8", "O": "\u00d8",
           "ss": "\u00df", "l": "\u0142", "L": "\u0141", "ae": "\u00e6", "AE": "\u00c6",
           "aa": "\u00e5", "AA": "\u00c5", "i": "i", "j": "j", "%": "%", "&": "&",
           "#": "#", "_": "_", "$": "$", "{": "{", "}": "}", "textbar": "|",
           "textbackslash": "\\", "times": "\u00d7"}
SPACES = {",", ";", ":", " ", "\n", "\t", "quad", "qquad", "enspace", "thinspace", "hfill", "space"}
IGNORED = {"noindent", "indent", "-", "/", "@", "!", "nobreak", "allowbreak", "relax",
           "centering", "raggedright", "small", "footnotesize", "normalsize", "protect",
           "qedhere", "upshape", "normalfont", "leavevmode", "sloppy"}
BREAKS = {"par", "medskip", "smallskip", "bigskip"}
WRAP = {"emph": "em", "textit": "em", "textsl": "em", "textbf": "strong", "texttt": "code",
        "underline": "u", "textsuperscript": "sup", "textsubscript": "sub"}
PLAIN_WRAP = {"textrm", "textsf", "textsc", "text", "mbox", "textnormal", "textup", "hbox",
              "makebox", "uppercase", "MakeUppercase"}
SWITCHES = {"em": "em", "it": "em", "itshape": "em", "bf": "strong", "bfseries": "strong",
            "sl": "em", "sc": None, "rm": None, "sf": None, "tt": "code", "ttfamily": "code",
            "sffamily": None, "rmfamily": None, "scshape": None}


def strip_comments(tex):
    return re.sub(r"(?<!\\)((?:\\\\)*)%[^\n]*", r"\1", tex)


def read_group(s, i, opener="{", closer="}"):
    """s[i] is opener; return (content, index after closer)."""
    depth, j, braces = 0, i, 0
    while j < len(s):
        c = s[j]
        if c == "\\":
            j += 2
            continue
        if opener != "{":
            if c == "{":
                braces += 1
            elif c == "}":
                braces -= 1
        if c == opener and braces == 0:
            depth += 1
        elif c == closer and braces == 0:
            depth -= 1
            if depth == 0:
                return s[i + 1:j], j + 1
        j += 1
    raise ValueError("unbalanced %s in TeX near %r" % (opener, s[i:i + 60]))


def skip_ws(s, i):
    while i < len(s) and s[i] in " \t\n":
        i += 1
    return i


def read_arg(s, i):
    i = skip_ws(s, i)
    if i >= len(s):
        return "", i
    if s[i] == "{":
        return read_group(s, i)
    if s[i] == "\\":
        m = re.compile(r"\\([a-zA-Z]+|.)", re.S).match(s, i)
        return m.group(0), m.end()
    return s[i], i + 1


def read_opt(s, i):
    j = skip_ws(s, i)
    if j < len(s) and s[j] == "[":
        return read_group(s, j, "[", "]")
    return None, i


def find_env_end(s, i, name):
    """i is just after \\begin{name}; return (body, index after \\end{name})."""
    pat = re.compile(r"\\(begin|end)\{%s\}" % re.escape(name))
    depth = 1
    for m in pat.finditer(s, i):
        depth += 1 if m.group(1) == "begin" else -1
        if depth == 0:
            return s[i:m.start()], m.end()
    raise ValueError("missing \\end{%s}" % name)


def find_dollar(s, i, token):
    depth, j = 0, i
    while j < len(s):
        if depth == 0 and s.startswith(token, j):
            return j
        if s[j] == "\\":
            j += 2
            continue
        depth += {"{": 1, "}": -1}.get(s[j], 0)
        j += 1
    raise ValueError("unclosed %s in TeX near %r" % (token, s[i:i + 60]))


def split_top(s, pattern):
    """Split s at matches of pattern that are outside braces and environments."""
    parts, depth, last, j = [], 0, 0, 0
    rx = re.compile(pattern)
    while j < len(s):
        m = rx.match(s, j)
        if m and depth == 0:
            parts.append(s[last:j])
            last = j = m.end()
            continue
        if s.startswith("\\begin{", j):
            depth += 1
        elif s.startswith("\\end{", j):
            depth -= 1
        if s[j] == "\\":
            j += 2
            continue
        depth += {"{": 1, "}": -1}.get(s[j], 0)
        j += 1
    parts.append(s[last:])
    return parts


class Ctx(object):
    """Shared state of one build."""

    def __init__(self, macros):
        self.macros = macros            # {"\\name": body with #n}
        self.math = []                  # (owner, tex, display)
        self.unknown = {}               # command -> sorted set of owners
        self.problems = []              # (owner, message)

    def add_math(self, owner, tex, display):
        self.math.append((owner, tex.strip(), display))
        return PH % (len(self.math) - 1)

    def note_unknown(self, cmd, owner):
        self.unknown.setdefault(cmd, set()).add(owner)


class Converter(object):
    def __init__(self, ctx, owner, ref_numbers=None, cite=None):
        self.ctx = ctx
        self.owner = owner
        self.refs = ref_numbers or {}
        self.cite = cite or (lambda key: (None, key))

    def convert(self, tex):
        try:
            out = self.inline(strip_comments(tex or "").strip())
        except (ValueError, RecursionError) as exc:
            self.ctx.problems.append((self.owner, str(exc)))
            return "<code>%s</code>" % html.escape(tex)
        return out

    def block(self, tex):
        parts = [p.strip() for p in self.convert(tex).split("<!--par-->")]
        out = []
        for p in parts:
            if not p:
                continue
            if re.match(r"^<(ul|ol|div|table)\b", p):
                out.append(p)
            else:
                out.append("<div class=\"para\">%s</div>" % p)
        return "\n".join(out)

    def math_fix(self, tex):
        """Resolve labels and references inside math before rendering."""
        tags = []

        def label(m):
            number = self.refs.get(m.group(1))
            if number:
                tags.append(number)
            return ""

        def ref(m):
            number = self.refs.get(m.group(2))
            if number is None:
                return r"\text{(see paper)}"
            return r"\text{(%s)}" % number if m.group(1) else r"\text{%s}" % number

        tex = re.sub(r"\\label\{([^}]*)\}", label, tex)
        tex = re.sub(r"\\(eq)?ref\{([^}]*)\}", ref, tex)
        tex = re.sub(r"\\cite(?:\[[^\]]*\])?\{([^}]*)\}",
                     lambda m: r"\text{[%s]}" % self.cite(m.group(1))[1], tex)
        return tex, tags

    def display(self, name, body):
        tex, tags = self.math_fix(body)
        base = name.rstrip("*")
        if base in ("align", "eqnarray"):
            tex = "\\begin{aligned}%s\\end{aligned}" % tex
        elif base in ("gather", "multline"):
            tex = "\\begin{gathered}%s\\end{gathered}" % tex
        if tags:
            tex += "\\tag{%s}" % ", ".join(tags)
        return ("<div class=\"display\" tabindex=\"0\">%s</div>"
                % self.ctx.add_math(self.owner, tex, True))

    def math_inline(self, body):
        tex, _ = self.math_fix(body)
        return self.ctx.add_math(self.owner, tex, False)

    def inline(self, s, depth=0):
        if depth > 40:
            raise ValueError("macro recursion")
        out, i, n = [], 0, len(s)
        while i < n:
            c = s[i]
            if s.startswith("$$", i):
                j = find_dollar(s, i + 2, "$$")
                out.append(self.display("equation*", s[i + 2:j]))
                i = j + 2
            elif c == "$":
                j = find_dollar(s, i + 1, "$")
                out.append(self.math_inline(s[i + 1:j]))
                i = j + 1
            elif c == "\\":
                i = self.command(s, i, out, depth)
            elif c == "{":
                body, i = read_group(s, i)
                out.append(self.inline(body, depth + 1))
            elif c == "}":
                raise ValueError("stray closing brace near %r" % s[max(0, i - 40):i + 1])
            elif c == "~":
                out.append("\u00a0")
                i += 1
            elif s.startswith("``", i):
                out.append("\u201c")
                i += 2
            elif s.startswith("''", i):
                out.append("\u201d")
                i += 2
            elif c == "`":
                out.append("\u2018")
                i += 1
            elif c == "'":
                out.append("\u2019")
                i += 1
            elif s.startswith("---", i):
                out.append("\u2014")
                i += 3
            elif s.startswith("--", i):
                out.append("\u2013")
                i += 2
            elif c == "\n":
                j = skip_ws(s, i)
                out.append("<!--par-->" if s[i:j].count("\n") > 1 else " ")
                i = j
            else:
                out.append(html.escape(c, quote=False))
                i += 1
        return "".join(out)

    def command(self, s, i, out, depth):
        if s.startswith("\\\\", i):
            _, j = read_opt(s, i + 2)
            out.append("<br>")
            return j
        m = re.compile(r"\\([a-zA-Z]+\*?|.)", re.S).match(s, i)
        if not m:
            return i + 1
        cmd, j = m.group(1), m.end()
        bare = cmd.rstrip("*") or cmd
        if bare == "(" or bare == "[":
            close = "\\)" if bare == "(" else "\\]"
            k = s.find(close, j)
            if k < 0:
                raise ValueError("unclosed math \\%s" % bare)
            body = s[j:k]
            out.append(self.math_inline(body) if bare == "(" else self.display("equation*", body))
            return k + 2
        if bare == "begin":
            name, j = read_arg(s, j)
            body, end = find_env_end(s, j, name)
            out.append(self.environment(name, body, depth))
            return end
        if bare in WRAP:
            arg, j = read_arg(s, j)
            out.append("<%s>%s</%s>" % (WRAP[bare], self.inline(arg, depth + 1), WRAP[bare]))
            return j
        if bare in PLAIN_WRAP:
            arg, j = read_arg(s, j)
            out.append(self.inline(arg, depth + 1))
            return j
        if bare in SWITCHES:
            rest = self.inline(s[j:].lstrip(), depth + 1)
            tag = SWITCHES[bare]
            out.append("<%s>%s</%s>" % (tag, rest, tag) if tag else rest)
            return len(s)
        if bare in ("cite", "citep", "citet"):
            opt, j = read_opt(s, j)
            keys, j = read_arg(s, j)
            links = []
            for key in [k.strip() for k in keys.split(",") if k.strip()]:
                href, label = self.cite(key)
                text = html.escape(label)
                links.append("<a href=\"%s\">%s</a>" % (html.escape(href), text) if href else text)
            tail = ", " + self.inline(opt, depth + 1) if opt else ""
            out.append("<span class=\"cite\">[%s%s]</span>" % (", ".join(links), tail))
            return j
        if bare in ("ref", "eqref", "cref", "Cref", "autoref", "pageref"):
            label, j = read_arg(s, j)
            number = None if bare == "pageref" else self.refs.get(label)
            if number is None:
                out.append("(see paper)")
            else:
                out.append("(%s)" % html.escape(number) if bare == "eqref" else html.escape(number))
            return j
        if bare == "label":
            _, j = read_arg(s, j)
            return j
        if bare in ("hspace", "vspace", "phantom", "hphantom", "vphantom", "addcontentsline"):
            _, j = read_arg(s, j)
            out.append(" ")
            return j
        if bare in ("paragraph", "subparagraph"):
            arg, j = read_arg(s, j)
            out.append("<!--par--><strong>%s</strong> " % self.inline(arg, depth + 1))
            return j
        if bare == "footnote":
            arg, j = read_arg(s, j)
            out.append(" (%s)" % self.inline(arg, depth + 1))
            return j
        if bare in ("href", "url", "nolinkurl", "doi", "arxiv"):
            first, j = read_arg(s, j)
            url = first.replace("\\", "")
            if bare == "href":
                second, j = read_arg(s, j)
                text = self.inline(second, depth + 1)
            elif bare == "doi":
                text, url = "doi:" + html.escape(url), "https://doi.org/" + url
            elif bare == "arxiv":
                text, url = "arXiv:" + html.escape(url), "https://arxiv.org/abs/" + url
            else:
                text = html.escape(url)
            if re.match(r"https?://", url):
                out.append("<a href=\"%s\">%s</a>" % (html.escape(url), text))
            else:
                out.append(text)
            return j
        if cmd in ACCENTS or (bare in ACCENTS and len(bare) == 1):
            arg, j = read_arg(s, j)
            letter = arg.replace("\\i", "i").replace("\\j", "j")
            out.append(unicodedata.normalize("NFC", letter[:1] + ACCENTS[bare]) + letter[1:])
            return j
        if bare in SYMBOLS:
            if bare.isalpha() and s.startswith("{}", j):
                j += 2
            elif bare.isalpha():
                j = skip_ws(s, j)
            out.append(html.escape(SYMBOLS[bare], quote=False))
            return j
        if cmd in SPACES or bare in SPACES:
            out.append(" ")
            return j
        if bare in IGNORED:
            return j
        if bare in BREAKS:
            out.append("<!--par-->")
            return j
        if bare in ("newline", "linebreak"):
            out.append("<br>")
            return j
        body = self.ctx.macros.get("\\" + bare)
        if body is not None:
            nargs = max([int(d) for d in re.findall(r"#(\d)", body)] or [0])
            for k in range(1, nargs + 1):
                arg, j = read_arg(s, j)
                body = body.replace("#%d" % k, arg)
            out.append(self.inline(body, depth + 1))
            return j
        # A math-only command in text mode is unknown here as well.
        self.ctx.note_unknown("\\" + bare, self.owner)
        out.append("<code>\\%s</code>" % html.escape(bare))
        return j

    def environment(self, name, body, depth):
        if name in DISPLAY_ENVS:
            return self.display(name, body)
        if name in ("enumerate", "itemize", "description"):
            _, start = read_opt(body, 0)
            tag = "ol" if name == "enumerate" else "ul"
            items = []
            for part in split_top(body[start:], r"\\item(?![a-zA-Z])")[1:]:
                label, k = read_opt(part, 0)
                head = ("<span class=\"itemlabel\">%s</span> " % self.inline(label, depth + 1)
                        if label is not None else "")
                text = self.inline(part[k:].strip(), depth + 1).replace("<!--par-->", "<br>")
                items.append("<li%s>%s%s</li>" % (" class=\"labelled\"" if head else "", head, text))
            return "<!--par--><%s>%s</%s><!--par-->" % (tag, "".join(items), tag)
        if name in ("center", "quote", "quotation", "flushleft"):
            return "<!--par-->%s<!--par-->" % self.inline(body.strip(), depth + 1)
        if name in ("tabular", "tabular*"):
            j = 0
            if name == "tabular*":
                _, j = read_arg(body, j)
            _, j = read_opt(body, j)
            _, j = read_arg(body, j)
            rest = re.sub(r"\\(hline|toprule|midrule|bottomrule)(?![a-zA-Z])", "", body[j:])
            rest = re.sub(r"\\c(line|midrule)(\([^)]*\))?\{[^}]*\}", "", rest)
            rows = []
            for row in split_top(rest, r"\\\\(\[[^\]]*\])?"):
                if not row.strip():
                    continue
                cells = "".join("<td>%s</td>" % self.inline(c.strip(), depth + 1)
                                for c in split_top(row, "&"))
                rows.append("<tr>%s</tr>" % cells)
            return ("<!--par--><div class=\"scroll\" tabindex=\"0\"><table>%s</table></div><!--par-->"
                    % "".join(rows))
        self.ctx.note_unknown("begin{%s}" % name, self.owner)
        return "<code>%s</code>" % html.escape("\\begin{%s}%s\\end{%s}" % (name, body, name))


GREEK = {"alpha": "\u03b1", "beta": "\u03b2", "gamma": "\u03b3", "delta": "\u03b4",
         "Psi": "\u03a8", "psi": "\u03c8", "zeta": "\u03b6", "kappa": "\u03ba", "sigma": "\u03c3",
         "rho": "\u03c1", "lambda": "\u03bb", "mu": "\u03bc", "nu": "\u03bd", "pi": "\u03c0",
         "tau": "\u03c4", "omega": "\u03c9", "eta": "\u03b7", "epsilon": "\u03b5",
         "Delta": "\u0394", "Sigma": "\u03a3", "cdot": "\u00b7", "times": "\u00d7",
         "ne": "\u2260", "neq": "\u2260", "le": "\u2264", "ge": "\u2265", "to": "\u2192",
         "pm": "\u00b1", "in": "\u2208", "star": "\u22c6", "ast": "\u2217", "nabla": "\u2207"}


def plain(tex, refs=None):
    """Readable plain text; math stays as TeX between dollar signs."""
    refs = refs or {}
    t = strip_comments(tex or "")
    t = re.sub(r"\\label\{[^}]*\}", "", t)
    t = re.sub(r"\\(eq)?ref\{([^}]*)\}",
               lambda m: ("(%s)" % refs[m.group(2)] if m.group(1) else refs[m.group(2)])
               if m.group(2) in refs else "(see paper)", t)
    t = re.sub(r"\\cite(?:\[([^\]]*)\])?\{([^}]*)\}",
               lambda m: "[%s%s]" % (m.group(2), ", " + m.group(1) if m.group(1) else ""), t)
    for _ in range(3):
        t = re.sub(r"\\(emph|textbf|textit)\{([^{}]*)\}", r"\2", t)
    t = re.sub(r"\\(begin|end)\{(enumerate|itemize)\}", "\n", t)
    t = re.sub(r"\\item(?![a-zA-Z])", "\n- ", t)
    pieces = re.split(r"(\\\(.*?\\\)|\\\[.*?\\\]|\$\$.*?\$\$|\$[^$]*\$|\\begin\{(?:equation|align|gather|multline)\*?\}.*?\\end\{(?:equation|align|gather|multline)\*?\})",
                      t, flags=re.S)
    for i in range(0, len(pieces), 2):
        pieces[i] = pieces[i].replace("``", "\u201c").replace("''", "\u201d").replace("~", " ")
    t = "".join(pieces)
    t = re.sub(r"[ \t]+", " ", t)
    return re.sub(r"\n\s*\n+", "\n\n", t).strip()


def cites_as_numbers(tex, cite):
    r"""\cite[opt]{a,b} -> [1, 2, opt]; cite(key) returns the printed reference number."""
    def one(m):
        labels = [str(cite(k.strip())) for k in m.group(2).split(",") if k.strip()]
        return "[%s%s]" % (", ".join(labels), ", " + m.group(1) if m.group(1) else "")
    return re.sub(r"\\cite[pt]?(?:\[([^\]]*)\])?\{([^}]*)\}", one, tex)


DISPLAY_RX = re.compile(r"\\begin\{(equation|align|gather|multline|eqnarray)(\*?)\}(.*?)\\end\{\1\2\}"
                        r"|(?<!\\)\\\[(.*?)\\\]|\$\$(.*?)\$\$", re.S)


def llms(tex, refs, cite):
    """Plain text with LaTeX math: displays between \\[ and \\] with their printed number."""
    t = cites_as_numbers(strip_comments(tex or ""), cite)

    def resolve(s):
        def one(m):
            number = refs.get(m.group(2))
            if number is None:
                return "(see paper)"
            return "(%s)" % number if m.group(1) else str(number)
        return re.sub(r"\\(eq)?ref\{([^}]*)\}", one, s)

    blocks = []

    def display(m):
        env = m.group(1)
        body = m.group(3) if env else (m.group(4) if m.group(4) is not None else m.group(5))
        numbers = [str(refs[x]) for x in re.findall(r"\\label\{([^}]*)\}", body) if x in refs]
        body = resolve(re.sub(r"\\label\{[^}]*\}", "", body))
        body = "\n".join(line.strip() for line in body.split("\n") if line.strip())
        if env in ("align", "eqnarray"):
            body = "\\begin{aligned}\n%s\n\\end{aligned}" % body
        elif env in ("gather", "multline"):
            body = "\\begin{gathered}\n%s\n\\end{gathered}" % body
        tag = " (%s)" % ", ".join(numbers) if numbers else ""
        blocks.append("\\[\n%s\n\\]%s" % (body, tag))
        return "\n\x01%d\x01\n" % (len(blocks) - 1)

    t = DISPLAY_RX.sub(display, t)
    t = resolve(re.sub(r"\\label\{[^}]*\}", "", t))
    pieces = re.split(r"(\\\(.*?\\\)|(?<!\\)\$[^$]*\$)", t, flags=re.S)
    for i in range(0, len(pieces), 2):
        p = re.sub(r"\\setlength\{[^}]*\}\{[^}]*\}", "", pieces[i])
        p = re.sub(r"\\(?:begin|end)\{(?:enumerate|itemize)\}(?:\[[^\]]*\])?", "\n", p)
        p = re.sub(r"\\item(?![a-zA-Z])", "\n- ", p)
        p = re.sub(r"\\(?:par|medskip|smallskip|bigskip)(?![a-zA-Z])", "\n\n", p)
        p = re.sub(r"\\(?:noindent|qedhere)(?![a-zA-Z])", "", p)
        p = re.sub(r"\\S(?![a-zA-Z])~?", "\u00a7", p)
        p = p.replace("---", "\u2014").replace("--", "\u2013").replace("``", "\u201c").replace("''", "\u201d")
        pieces[i] = p.replace("~", " ")
    t = "".join(pieces)
    for _ in range(3):
        t = re.sub(r"\\(?:emph|textbf|textit|paragraph)\{((?:[^{}]|\{[^{}]*\})*)\}", r"\1", t)
    t = re.sub(r"[ \t]+", " ", t)
    t = re.sub(r" *\n *", "\n", t)
    t = re.sub(r"\n{3,}", "\n\n", t)
    t = re.sub(r"\n*\x01(\d+)\x01\n*", lambda m: "\n" + blocks[int(m.group(1))] + "\n", t)
    return t.strip()


def title_text(tex, refs=None):
    """One line without TeX markup, for <title> and meta tags."""
    t = plain(tex, refs).replace("$", "").replace("\\(", "").replace("\\)", "")
    t = re.sub(r"\\([a-zA-Z]+)", lambda m: GREEK.get(m.group(1), m.group(1)), t)
    t = t.replace("\\", " ").replace("{", "").replace("}", "")
    return re.sub(r"\s+", " ", t).strip()
