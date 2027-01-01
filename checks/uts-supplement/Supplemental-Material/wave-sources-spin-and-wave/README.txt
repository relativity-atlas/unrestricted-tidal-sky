wave-sources-spin-and-wave
==========================

What the script computes
The spin x wave and wave x wave second-order sources of the lower extreme equation on the Robinson-Trautman
quadrupole wave over Schwarzschild in outgoing coordinates: the three columns S_full, T_0 Q_2 and -S_G[G_2] of
the two table rows, as exact functions on the patch and at M = 1, r = 4, x = 1/2, u = 0, compared exactly with
the table. It also checks on the patch that S_full - T_0 Q_2 = -S_G[G_2].

Definitions the script spells out
Where the paper states them, the paper's wording governs: the signature (+---) as the negative of the displayed
metric; the affine lift (background plus eps times the first-order wave coefficient plus a times the slow-Kerr
tangent g'_{u phi} = -2M(1-x^2)/r, g'_{r phi} = 1-x^2, no second-order metric coefficient); F_3 = delta + 4 beta
- tau, F_4 = D + 4 epsilon - rho, d_3 = deltabar - taubar + betabar + 3 alpha + 4 pi, d_4 = Delta + 3 gamma -
gammabar + 4 mu + mubar and the lower operator d_4 F_4 - d_3 F_3 - 3 Psi_2; the background outgoing Kinnersley
tetrad; the profile varpi = exp(-2u/M), Y = P_2(x) and the first-order lower extreme
phi = 3 varpi (1-x^2)(r/M-1)/r^2; mixed coefficients per unit variation, the wave-square row as the ordinary
quadratic Taylor coefficient.
The paper prints the perturbed tetrad (spin direction: the outgoing Kinnersley tetrad of Kerr to first order
in a; wave direction: l = d_r, n = d_u - (g_uu/2) d_r, m = e^f m_0, rotated about l so that Psi_1 = Psi_3 = 0 at
first order) in the appendix "Exact curvature-wave equations and their differential content", subsection
"Explicit higher-order source calculations".
Choices the paper does not print, stated in the script: the source operator S_G as one half of Teukolsky's
source structure acting on the Einstein tensor G_ab = R_ab - g_ab R/2; the Weyl signs Psi_2 = -C(l,m,mbar,n),
Psi_4 = -C(n,mbar,n,mbar) with R^a_{bcd} = d_c Gamma^a_{db} - ..., so that Psi_2 = -M/r^3 on the background.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Exact curvature-wave equations and their differential content', subsection
'Explicit higher-order source calculations':
    Spin $\times$ wave&$801i/8192$&$3177i/32768$&$27i/32768$\\
    Wave $\times$ wave&$-333/4096$&$1197/4096$&$-765/2048$\\

How to run it
From inside this folder: python3 wave_sources_spin_and_wave.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the inputs, the tetrad used, the six
computed values, the values stated in the paper, AGREES or DIFFERS for each of them and for the whole (the result
of exact comparisons), the checks listed above, and the Python and SymPy versions, and writes
wave_sources_spin_and_wave.json beside itself with the same content.

Versions of the reference run
Python 3.12.14 (main, Sep  3 2026, 03:46:19) [Clang 21.1.8 ]
SymPy 1.14.0

Run time
0.5 minutes (about 31 seconds) on the reference run
