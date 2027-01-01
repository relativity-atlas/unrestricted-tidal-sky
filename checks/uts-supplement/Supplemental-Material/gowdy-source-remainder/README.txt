gowdy-source-remainder
======================

What the script computes
On the polarized Gowdy family ds^2 = e^{2B}(-dt^2 + a^2 dx^2) + t(e^P dy^2 + e^{-P} dz^2) with
P = N^(-m-2) f(t;a) cos(N x), the script builds the exact scalar expression L_g U obtained by inserting the two
Bianchi rows for kappa and sigma into the third (Ricci) row before the outer derivatives act, normalizes it by
its time-time principal coefficient, and differentiates its coefficients with respect to a at fixed (t, x) at
a = 1. It forms the source src = -(dot L_2 d d U + dot L_1 d U + dot L_0 U) at the marked event (t, x) = (1, 0)
for both extremes (U_+ with the dyad as given, U_- with the dyad legs exchanged) and compares the remainder
src(1,0) - N^(2-m) exactly with the paper for m = 2 and m = 3. The jets of P and B at the event are exact: f is
expanded from its ODE and B from its quadrature. The remainder is returned for general m as well.

Checks made on the way
Psi_1 = Psi_3 = 0 and Psi_0 = U_+; the paper's display -4 e^{2B} U_pm = D_pm^2 P + (t^{-1} - 2 D_pm B) D_pm P;
the constraint B_x = t P_t P_x/2 and the vacuum equations through second derivatives at the event; the launch
values U_pm(1,0) = N^(-m)/(2a^2) and d_x^2 U_pm(1,0) = -N^(2-m)/(2a^2); and the normalized principal part
d_t^2 - a^(-2) d_x^2 for both extremes.

Definitions the script spells out
Where the paper states them, the paper's wording governs (metric, profile, quadrature, null legs, Riemann
convention and raw contractions, the elimination, the normalization and the source formula). The screen leg is
m = (e^{-P/2} d_y + i e^{P/2} d_z)/sqrt(2t), the leg of the polarized Gowdy subsection of the wave appendix; with
this leg the launch values have the printed sign.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Wave-source recovery and limitations of extreme-only evolution',
subsection 'An exact vacuum test at the regularity threshold':
    With this operator the remainder at the marked event is exactly $-\tfrac98N^{-m}$ for $m=2,3$ (the screen leg is that of the polarized Gowdy frame of
    Appendix~\ref{app:wave-gowdy}; Supplemental Material \cite{supp}).

How to run it
From inside this folder: python3 gowdy_source_remainder.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the inputs, the computed values, the
values stated in the paper, AGREES or DIFFERS (the result of exact comparisons), and the Python and SymPy
versions, and writes gowdy_source_remainder.json beside itself with the same content. The exit code is 0 exactly
when it prints AGREES.

Control
python3 gowdy_source_remainder.py --mutate lets the outer derivatives act only on the numerators, holding
1/(3 Psi_2) constant, which the paper excludes. The remainder then becomes -(9/16) N^(-m), the script prints
DIFFERS, exits with code 1, and writes gowdy_source_remainder_mutated.json.

Versions of the reference run
Python 3.12.14 (main, Sep  3 2026, 03:46:19) [Clang 21.1.8 ]
SymPy 1.14.0

Run time
0.2 minutes (about 13 seconds) on the reference run
