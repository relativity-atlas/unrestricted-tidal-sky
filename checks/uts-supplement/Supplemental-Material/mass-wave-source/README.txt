mass-wave-source
================

What the script computes
The mass x wave second-order source S_full of the lower extreme equation on the Robinson-Trautman quadrupole wave.
On the Schwarzschild background (outgoing coordinates) the lower extreme operator T_0(M) is built from the outgoing
Kinnersley tetrad and its spin coefficients, differentiated with respect to the mass M while the first-order lower
extreme phi and the wave profile are held fixed, and S_full = -delta M (d_M T_0) phi is compared exactly with the
display and, at M = 1, r = 4, x = 1/2, u = 0, with the table value -27/1024.

Definitions the script spells out
The script uses these definitions explicitly, marked in its comments as "definition used"; where the paper
states them, the paper's wording governs: F_3 = delta + 4 beta - tau and F_4 = D + 4 epsilon - rho (with
F_3 Psi_4 = -3 Psi_2 nu and F_4 Psi_4 = -3 Psi_2 lambda); d_3 = deltabar - taubar + betabar + 3 alpha + 4 pi and
d_4 = Delta + 3 gamma - gammabar + 4 mu + mubar; the lower operator d_4 F_4 - d_3 F_3 - 3 Psi_2 with its
coefficients on the background. Stated choices: the signature (+---) of the paper as the negative of the displayed
metric, and the outgoing Kinnersley tetrad l = d_r, n = d_u - (F/2) d_r, m = (d_theta + i/sin(theta) d_phi)/(sqrt(2) r)
with F = 1 - 2M/r.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Exact curvature-wave equations and their differential content', subsection
'Explicit higher-order source calculations':
    S_{\rm full}=\frac{3\delta M}{2r^4} \varpi'(\partial_\theta^2-\cot\theta\,\partial_\theta)Y .
    [...]
    Mass $\times$ wave&$-27/1024$&$0$&$-27/1024$\\

How to run it
From inside this folder: python3 mass_wave_source.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the computed source, the value stated in
the paper, AGREES or DIFFERS for the display, the table point and the whole (the result of exact comparisons), and
the Python and SymPy versions, and writes mass_wave_source.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
0.01 minutes (about 0.6 seconds) on the reference run
