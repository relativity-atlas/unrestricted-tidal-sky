sky-shear-difference
====================

What the script computes
Two first-order slope skies with the same quartic P = (z^2 - e^2)(1 - e^2 z^2), one with T' = 0 and one with
T' = e(zbar - z). It changes to the unit dyad o' = (o + e iota)/sqrt(1+e^2), iota' = (iota - e o)/sqrt(1+e^2)
centered on the ray z = e, transforms P (bidegree (4,0)) and T' (bidegree (5,1)) to the new sky coordinate, and
evaluates the signed shear m(z) = -d_zbar T'(0,0)/P_z(0) of each sky on that ray. It compares the difference of
the two shears, and its limit as e -> 0, exactly with the paper. The transformation is done twice: by the change
of sky coordinate with its homogeneity weights, and by substituting the new dyad into the homogeneous forms in
two-spinor components. It also checks that the four on-axis slopes of the two skies agree.

Definitions the script uses
All are printed in the paper: the sky coordinate z as the direction of o + z iota; the quartic
P(z) = Psi_0 + 4 Psi_1 z + 6 Psi_2 z^2 + 4 Psi_3 z^3 + Psi_4 z^4; the bidegree (5,1) of the first slope after the
affine and screen weights are removed; and the signed shear m(z) = -d_zbar T'(0,0)/P_z(0) with the sky coordinate
centered at the simple root.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'What calibrated sky derivatives can distinguish', subsection 'Simple rays
with indistinguishable longitudinal slopes':
    The shear of the second sky minus that of the first is $-1/[2(1-e^2)(1+e^2)^2]$, tending to $-1/2$ (Supplemental Material \cite{supp}).

How to run it
From inside this folder: python3 sky_shear_difference.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the inputs, the computed values, the
values stated in the paper, AGREES or DIFFERS (the result of exact comparisons), and the Python and SymPy
versions, and writes sky_shear_difference.json beside itself with the same content. The exit code is 0 exactly
when it prints AGREES.

Control
python3 sky_shear_difference.py --mutate replaces d/d(zbar) in the shear formula by d/dz. The computed difference
then changes sign, the script prints DIFFERS, exits with code 1, and writes sky_shear_difference_mutated.json.

Versions of the reference run
Python 3.12.14 (main, Sep  3 2026, 03:46:19) [Clang 21.1.8 ]
SymPy 1.14.0

Run time
0.01 minutes (about 0.8 seconds) on the reference run
