kasner-mass-reading
===================

What the script computes
From the Kasner metric with exponents p = (-2, 3, 6)/7 and the first-axis frame, the script
computes the Weyl scalars, the spin coefficients, b, A, zeta and w, and evaluates the type-I mass
reading K = Re[2/w - w^2 (A - zeta b/3)^2], and also 2/w - g^(-1)(dw, dw).

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Curvature-selected symmetry, strain and the mass--twist relation',
subsection 'The type-I divergence, strain and the extended mass--twist relation':
    For an exact type-I check take Kasner with $p=(-2,3,6)/7$ on the first-axis branch. Here
    $\Psi_2=-9/(49t^2)$ and $w=kt^{2/3}$ with $k=(49/9)^{1/3}$. [...] Yet $\Kerr=-34t^{-2/3}/(81k)$
    varies

How to run it
From inside this folder: python3 kasner_reading.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the computed value, the
value stated in the paper, the word AGREES or DIFFERS (the result of an exact comparison), and the
Python and SymPy versions, and writes kasner_reading.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
0.05 minutes (about 3.0 seconds) on the reference run
