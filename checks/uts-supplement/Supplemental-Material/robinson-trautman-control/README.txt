robinson-trautman-control
=========================

What the script computes
From the Robinson-Trautman metric g = 2 du dr - (3x + 2M/r) du^2 - r^2 (dx^2 + dy^2)/(2 x^3) and l
= d_r, the script builds an auxiliary tetrad, rotates it about l until Psi_3 = 0, and computes rho,
lambda, nu, Psi_2, Psi_4 and the two rows of the lower vacuum Bianchi pair, symbolically in r, x, M
> 0.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Exact curvature-wave equations and their differential content', subsection
'Explicit higher-order source calculations':
    In this tetrad $\rho=-1/r$, $\lambda=3x^2/(2M)$ and $\nu=3x^{5/2}(2M+rx)/(4M^2)$. Here
    $\Psi_2=-M/r^3$, $\Psi_4=3x^2(rx-3M)/(2Mr^2)$. The lower Bianchi residual vanishes exactly.

How to run it
From inside this folder: python3 robinson_trautman_control.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the computed value, the
value stated in the paper, the word AGREES or DIFFERS (the result of an exact comparison), and the
Python and SymPy versions, and writes robinson_trautman_control.json beside itself with the same
content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
0.09 minutes (about 5.4 seconds) on the reference run
