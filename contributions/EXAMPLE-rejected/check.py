#!/usr/bin/env python3
"""Exact root multiplicities of the binary quartic p(z^4 + w^4) + 6 z^2 w^2. Prints one JSON record.

--mutate p=1/100   control: a nonzero p, on which the statement is false; the record must say FAIL.
"""
import json
import sys
from fractions import Fraction


def multiplicities(p):
    # c[k] is the coefficient of z^k w^(4-k)
    c = [p, Fraction(0), Fraction(6), Fraction(0), p]
    nonzero = [k for k, v in enumerate(c) if v != 0]
    at_zero = nonzero[0]             # order of vanishing at [z:w] = [0:1]
    at_infinity = 4 - nonzero[-1]    # order of vanishing at [z:w] = [1:0]
    return at_zero, at_infinity


def main(argv):
    p = Fraction(0)
    if argv:
        if len(argv) != 2 or argv[0] != "--mutate" or not argv[1].startswith("p="):
            raise SystemExit("usage: check.py [--mutate p=NUMBER]")
        p = Fraction(argv[1][2:])
    at_zero, at_infinity = multiplicities(p)
    ok = at_zero == 2 and at_infinity == 2
    record = {"STATUS": "PASS" if ok else "FAIL",
              "values": {"p": str(p), "multiplicity_at_zero": at_zero, "multiplicity_at_infinity": at_infinity}}
    print(json.dumps(record))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
