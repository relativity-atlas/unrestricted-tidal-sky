groebner-basis-one-additions
============================

What the script computes
An explicit certificate for the exact elimination in groebner-basis-one. The script rebuilds the 21 generators of the
ideal over the rationals (the 18 nonzero coefficient equations, as polynomials in (W, X), of Re E - K0 m^4 Z F^2; the
relation B P + 2 Re(gamma^3) = 0; t a - 1 = 0; s (g1^2 + g2^2) - 1 = 0), reads 21 cofactors h_i from
groebner_cofactors.json beside it, checks that the generators stored there are the rebuilt ones, and verifies by exact
expansion that
    h_1 g_1 + ... + h_21 g_21 = 1.
Six of the 21 cofactors are nonzero. The cofactors were produced by a lift in Singular through SageMath 10.9; the
script itself uses SymPy only, so the identity is checked independently of any Groebner-basis engine. An identity of
this kind shows that the ideal contains 1, i.e. that the equations have no common solution.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Which type-D geometries pass the two tests?', paragraph 'Acceleration':
    an exact elimination over the rationals, whose ideal has Gr\"obner basis one, confirms that constancy of $\Kerr$
    excludes every accelerating stratum of those normal forms, including the null orbits, on every sheet (the ideal
    combines the coefficient equations of constancy with auxiliary variables imposing a nonzero acceleration and a
    nonzero cube-root factor; two independent engines agree; the ideal, its generators and a certificate are in the
    Supplemental Material \cite{supp})

How to run it
From inside this folder: python3 groebner_certificate.py
It needs Python 3 with SymPy and nothing else. It reads groebner_cofactors.json (2003 bytes) and prints the generators,
the check that the stored generators equal the rebuilt ones, the cofactor identity, AGREES or DIFFERS, and the Python
and SymPy versions, and writes groebner_certificate.json beside itself. Exit status 0 means AGREES.
Option --perturb adds 1 to one cofactor (a changed certificate): the output must then be DIFFERS (exit status 1,
nothing written).

Versions of the reference run
Python 3.12.14 (main, Sep 3 2026, 03:46:19) [Clang 21.1.8 ]
SymPy 1.14.0

Run time
Under one second on the reference run.
