first-variation-witness
=======================

What the script computes
The first variation, at one event of open Kerr (a = 3/5, M = 13/20), of the combination
    (Delta - 3 gamma + gammabar + mu - mubar) sigma + (D + 3 epsbar - eps + rho - rhobar) lambdabar
along a vacuum family given by its jet data. Kerr is written in Plebanski-Carter form (signature +,-,-,-,
coordinates (tc, sg, pp, r), k = a^2 = 9/25) and the event is (tc, sg, pp, r) = (0, 0, 12/25, 144/125). The family is
specified by its metric 4-jet at the event, g(tau) = (x-jet of Kerr to degree 4) + tau h, where h is a homogeneous
quartic in the coordinates built from two null-wave curvature elements; the script prints h in full, term by term.
Because h is homogeneous of degree 4, the metric 3-jet at the event is Kerr's for every tau, so both shears vanish
at the event to first order. The script checks that the Ricci jet through x-degree 2 vanishes (the condition under
which the jet is the 4-jet of a real-analytic vacuum family, by the Cauchy--Kowalevski step cited in the paper),
builds the family's tetrad (Gram renormalisation, then null rotations about l and n until Psi1 = Psi3 = 0 through
x-degree 2), and computes the tau^1 coefficient of the combination at the event by three routes:
  1. directly from the family's own tetrad and spin coefficients;
  2. as the bracket of the displayed formula: the background operators applied to the tau^1 coefficients of sigma
     and lambda;
  3. as d/dtau of (eth S - S T), eth S = delta S - (beta - alphabar) S, S = tau + pibar, T = tau - pibar.
It compares each exactly (Gaussian rationals, no tolerance) with 23280512/15234375 - 6537632 i/3046875. A control on
the same code path, the exact Kerr-parameter family k -> 9/25 + tau/8, is printed on a second line and gives 0.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix passage on the first variation of the shear-derivative combination
(the display with the bracket on the right, followed by):
    A real-analytic vacuum family through open Kerr with $a=3/5$, $M=13/20$, for which this first-order combination
    is nonzero, exists. It is obtained by a Cauchy--Kowalevski realization of its jet data at one event \cite{folland}, is given
    there only by those jet data and has no closed form. At that event, in the axis frame, the first variation of
    the combination (the bracket on the right) is $\tfrac{23280512}{15234375}-\tfrac{6537632}{3046875}\,i$.

How to run it
From inside this folder: python3 first_variation_witness.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the inputs (Kerr data, event, tetrad
vectors at the event, the null-wave covectors, the jet h), the Ricci condition, the three values, AGREES or DIFFERS,
the control line, and the Python and SymPy versions, and writes first_variation_witness.json beside itself with the
same content. Exit status 0 means AGREES (and control zero).
Option --mutate adds 1 to the coefficient of x2 x3^3 in h_00 (a changed jet): the output must then be DIFFERS
(exit status 1, nothing written).

Conventions (definitions used, stated in the script's header): Weyl scalars Psi_i, spin coefficients and the Riemann
tensor as listed there; D = l^a d_a, Delta = n^a d_a, delta = m^a d_a; tetrad products l.n = 1, m.mbar = -1.
The tetrad at the event is printed. The family's tetrad differs from it at order tau only through the null
rotations that enforce Psi1 = Psi3 = 0.

Versions of the reference run
Python 3.12.14 (main, Sep 3 2026, 03:46:19) [Clang 21.1.8 ]
SymPy 1.14.0

Run time
About 6 seconds on the reference run (both lines).
