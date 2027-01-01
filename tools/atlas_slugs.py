"""Grid names and open-cell addresses, shared by build_site.py and gate_validate.py."""
import re

DOMAINS = ["event", "region", "transition"]
QUESTIONS = ["determination", "visibility", "stable recovery"]


def slug(s):
    return re.sub(r"[^a-z0-9]+", "-", str(s).lower()).strip("-")


def axis(value, names):
    """'Exact determination' -> 'determination', 'Event' -> 'event'."""
    v = str(value).strip().lower()
    for name in names:
        if v.endswith(name):
            return name
    return v


def cell_id(domain, question):
    return "%s-%s" % (domain, slug(question))


def cell_address(row):
    """The address of one row of records/open.json, as the site generates it."""
    return cell_id(axis(row.get("domain", ""), DOMAINS), axis(row.get("question", ""), QUESTIONS))
