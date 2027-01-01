teukolsky-route-differences
===========================

What the script computes
The signed differences between the Teukolsky expressions obtained by eliminating spin coefficients from the vacuum
Newman-Penrose Bianchi and Ricci identities, H_i = Psi_2 T_i^NP, and the projected Weyl wave operator,
(1/2) L^W_i = T_i^D - (3/2) b.b, for the upper (i = 0) and the lower (i = 4) extreme, acting on a test
component. It works with formal jets: every spin coefficient, its conjugate, Psi_0, Psi_2, Psi_4 and the test
component are independent symbols and every directional derivative of a symbol is a new symbol; only the
derivatives of Psi_2 are replaced, by the vacuum Bianchi identities with Psi_1 = Psi_3 = 0. Both sides are then
compared exactly as rational functions.

Definitions the script spells out
The script uses these definitions explicitly, marked in its comments as "definition used"; where the paper
states them, the paper's wording governs: T_i^D is the usual ordered type-D Teukolsky expression, including
-3 Psi_2, evaluated with the actual spin coefficients; the inner multiplier 1/Psi_2 of the elimination stays inside
the derivatives; the lower row replaces Psi_0 and lambda Delta - nu deltabar by Psi_4 and kappa delta - sigma D,
its two inner Bianchi equations having right sides -3 Psi_2 nu and -3 Psi_2 lambda. Stated choices: the ordered
type-D expressions are those of Teukolsky (1973), eqs. (2.12) and (2.14), in vacuum, and the elimination uses the
Ricci identities (4.2b) and (4.2j) of Newman and Penrose (1962).

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Exact curvature-wave equations and their differential content', subsection
'Derivation of the transverse projection':
    H_0-\tfrac12L^{\rm W}_0&=\tfrac{\Psi_0}{\Psi_2} [\lambda(\Delta+\mu-4\gamma)-\nu(\bar\delta+\pi-4\alpha)] +\tfrac32b\cdot b,\label{upper}\\
    H_4-\tfrac12L^{\rm W}_4&=\tfrac{\Psi_4}{\Psi_2} [\kappa(\delta+4\beta-\tau)-\sigma(D+4\epsilon-\rho)] +\tfrac32b\cdot b .\label{lower}

How to run it
From inside this folder: python3 teukolsky_routes.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the computed differences, the
statement of the paper, AGREES or DIFFERS for each line and for the whole (the result of exact comparisons), and
the Python and SymPy versions, and writes teukolsky_routes.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
0.01 minutes (about 0.6 seconds) on the reference run
