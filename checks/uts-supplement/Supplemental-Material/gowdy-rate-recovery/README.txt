gowdy-rate-recovery
===================

What the script computes
On polarized Gowdy the script checks the displayed rates as an identity on the vacuum jet, exhibits
an exact rational point where the two-by-two derivative of their right sides with respect to (w_+,
w_-) is invertible, and writes d_t Y = G(t, Y, d_x Y) explicitly, checking each component against
the time derivative on the vacuum jet.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Exact curvature-wave equations and their differential content', subsection
'Restricted closure in polarized Gowdy':
    Where the two-by-two derivative of these right sides with respect to $w_+,w_-$ is invertible,
    the two measured rates recover both characteristic derivatives locally, on a previously selected
    continuous branch in state space (the inverse is not global: for $\psi_+=\psi_-$ three values of $w_+=w_-$ can give the same
    pair of rates). Write
    $Y=(B,\psi_+,\psi_-,\mathcal V_+,\mathcal V_-)$. The vacuum equations give
    $\partial_tY=G(t,Y,\partial_xY)$.

How to run it
From inside this folder: python3 gowdy_rate_recovery.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the computed value, the
value stated in the paper, the word AGREES or DIFFERS (the result of an exact comparison), and the
Python and SymPy versions, and writes gowdy_rate_recovery.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
0.11 minutes (about 6.6 seconds) on the reference run
