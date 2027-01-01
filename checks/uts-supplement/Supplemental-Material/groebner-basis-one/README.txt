groebner-basis-one
==================

What the script computes
The exact elimination over the rationals whose ideal has Groebner basis one. The script writes the ideal out in
full and prints every generator: the 18 nonzero coefficients, as polynomials in (W, X), of
Re E - K0 m^4 Z F^2 (the coefficient equations of constancy of the reading, K0 its constant value), the relation
B P + 2 Re(gamma^3) = 0, and the two auxiliary equations t a - 1 = 0 (nonzero acceleration a) and
s (g1^2 + g2^2) - 1 = 0 (nonzero cube-root factor gamma = g1 + i g2). Field: the rationals; variables, in this
order: t, s, a, B, N, P, Q, g1, g2, K0; monomial order: graded reverse lexicographic. It computes the reduced
Groebner basis with SymPy and checks that it is [1], i.e. that the equations have no common solution, and compares
the number of coefficient equations (18) and the two auxiliary polynomials with the reference computation.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Which type-D geometries pass the two tests?', subsection 'The
two-coordinate family and its principal planes', paragraph 'Acceleration':
    an exact elimination over the rationals, whose ideal has Gr\"obner basis one, ... (the ideal combines the
    coefficient equations of constancy with auxiliary variables imposing a nonzero acceleration and a nonzero
    cube-root factor; two independent engines agree; the ideal, its generators and a certificate are in the
    Supplemental Material \cite{supp})

How to run it
From inside this folder: python3 groebner_basis_one.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the field, the variable and monomial
order, every generator, the reduced Groebner basis, AGREES or DIFFERS (the result of exact comparisons), and the
Python and SymPy versions, and writes groebner_basis_one.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
0.01 minutes (about 0.6 seconds) on the reference run
