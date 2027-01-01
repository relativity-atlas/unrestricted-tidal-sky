mass-wave-row
=============

What the script computes
All three entries of the mass x wave row of the second-order source table, and the mixed Einstein component
(G_2)_uu, on the Robinson-Trautman quadrupole wave over Schwarzschild in outgoing coordinates. The affine metric
is the Schwarzschild metric of mass M + deltaM plus epsilon_w times the first-order wave coefficient, with the
wave profile held fixed. The tetrad is l = d_r, n = d_u - (1/2) g_uu d_r, m = e^f m_0, rotated about l so that
Psi_1 = Psi_3 = 0 at first order; at epsilon_w = 0 it is the outgoing Kinnersley tetrad of mass M + deltaM, as the
paper states for this row. The script computes, as exact functions on the patch and at M = 1, r = 4, x = 1/2,
u = 0: S_full = -(d_M T) phi (the derivative of the lower operator in the mass, with phi held fixed); Q_2, the
mixed deltaM x epsilon_w coefficient of the full Psi_4, and T_0 Q_2; the mixed Einstein tensor G_2; and
-S_G[G_2], once from the paper's relation S_full - T_0 Q_2 = -S_G[G_2] and once by applying S_G to G_2.

Checks made on the way
The first-order wave is vacuum; Psi_2 = -M/r^3 on the background; the first-order lower extreme equals the
paper's phi = 3 varpi (1-x^2)(r/M-1)/r^2; the tetrad is transverse at first order; S_full equals the paper's
display; G_2 has only the uu component, so its nn projection is the only surviving source slot; the paper's
relation holds on the whole patch; and the normalization T_0 Psi_4^[1] = S_G[G^[1]] holds for a generic
non-vacuum first-order perturbation that excites all three source slots.

Definitions the script spells out
Where the paper states them, the paper's wording governs (signature, affine lift, tetrads, the operators F_3, F_4,
d_3, d_4 and the lower operator d_4 F_4 - d_3 F_3 - 3 Psi_2, the normalization of S_G and the relation between
the three columns). The structure of S_G is Teukolsky's source for the lower extreme (Teukolsky 1973,
Astrophys. J. 185, 635, Eq. (2.15)) with the stress tensor replaced by the Einstein tensor; its factor 1/2 is the
one the paper's normalization fixes. The Ricci tensor is R_bd = R^a_bad with the paper's Riemann convention, and
G_ab = R_ab - g_ab R/2.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Exact curvature-wave equations and their differential content', subsection
'Explicit higher-order source calculations':
    Mass $\times$ wave&$-27/1024$&$0$&$-27/1024$\\
    [...]
    The mixed Einstein component on the affine lift, with $R_{bd}=R^a{}_{bad}$ and the Riemann convention of
    Appendix~\ref{app:sky-gowdy}, is $(G_2)_{uu}=6\,\delta M \varpi'Y/r^2$. Its $nn$
    projection is the only surviving source slot.

How to run it
From inside this folder: python3 mass_wave_row.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the inputs, the computed values, the
values stated in the paper, AGREES or DIFFERS (the result of exact comparisons), and the Python and SymPy
versions, and writes mass_wave_row.json beside itself with the same content. The exit code is 0 exactly when it
prints AGREES.

Control
python3 mass_wave_row.py --mutate contracts the Riemann tensor on its first and fourth slots in the Ricci tensor.
The Einstein tensor then changes sign: (G_2)_uu and the column -S_G[G_2] computed from S_G flip (the latter to
+27/1024), the script prints DIFFERS, exits with code 1, and writes mass_wave_row_mutated.json.

Versions of the reference run
Python 3.12.14 (main, Sep  3 2026, 03:46:19) [Clang 21.1.8 ]
SymPy 1.14.0

Run time
0.7 minutes (about 43 seconds) on the reference run
