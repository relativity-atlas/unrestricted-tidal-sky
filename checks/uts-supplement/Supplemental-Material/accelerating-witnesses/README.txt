accelerating-witnesses
======================

What the script computes
For R = 1 and R = 2 the script writes down the accelerating twisting vacuum metric named in the paper
(Plebanski-Demianski in the Griffiths-Podolsky normalized rotating form, acceleration and twist one, mass
parameter R^3/8, NUT parameter zero, remaining constants k = R^4 and eps = R^2/4 + R^6), checks that its Ricci
tensor vanishes identically (exact rational-function arithmetic in the two non-ignorable coordinates), and at
the event p = 0, r = R computes in the repeated-ray tetrad: Psi_2; rho, mu, tau, pi; the screen bracket B and its
length; N|B|, N log|B|, the screen turning omega_scr(E); N log|Psi_2| and N arg Psi_2; w, Dw, Delta w, Nw; and the
mass reading in three ways (the frame formula of the appendix, Eq. (optmass), and the tetrad-free Eq. (mass)).
It compares each with the printed value, then the printed comparisons between the two events (the gradient
difference -9 e^3, the conformal shift df = 3 e^3 that maps tau, pi at R = 1 to those at R = 2, the station slope
-6 and the bound 11/2, and three pieces of algebra printed with the families: the extreme ratios, the
expansion differences and the determinant 8ca^2). It also checks seven identities the paper states for these
quantities (Eq. long, S = tau + conj(pi) = |B|/sqrt2, Eq. screen, N log|Psi_2| = 3 sqrt2 Im tau, the real-screen
split, Goldberg-Sachs, |tau| = |pi|).

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix on the local analytic realizations:
    At $t=0$ the radii $R=1,2$ label different accelerating type-D vacua. In the normalized rotating form of
    Griffiths and Podolsk\'y \cite{gp}, their acceleration and twist parameters are one, their mass parameter is
    $R^3/8$, their NUT parameter is zero, and the remaining constants are $R^4$ and $R^2/4+R^6$. [...] At $p=0,\ r=R$
    these metrics give precisely the common longitudinal data and the different mixed coefficients used in
    Section~\ref{sec:survives}.
Section "Two vacuum events with different transverse slopes":
    At the marked radii $R=1,2$, with the tetrad and orientation of Appendix~\ref{app:observations-B}, both have \[
    \rho=\mu=\frac1{\sqrt2},\qquad B=2E. \] Their mixed coefficients are \[
    \tau=\pi=\frac{1-iR^2}{\sqrt2}. \] [...] magnitude slopes of $-3$ and $-12$ along $N$. The phase slope is $-3$ in
    both. [...] the corresponding curvature mass readings are $5$ and $65$
and, in the same section, "$N|B|=-2$ and $-8$ along $N$"; appendix on the real-screen calculation: "At the $R=1$
event [...] $N\log|B|=-1$ and $\omega_{\rm scr}(E)=-1$"; appendix on the mass scalar: "$w=2$, $Dw=-\sqrt2$,
$\Delta w=\sqrt2$ and $Nw=2(R^2+i)$. Thus $\Real[2/w-2Dw\,\Delta w+(Nw)^2]=1+4R^4$".

Conventions
Items 1 to 5 are printed in the paper (appendix "Analytic vacuum realization of the optical counterexample":
the metric, the assignment k = R^4 and eps = R^2/4 + R^6, the null legs with dr(l) < 0, the orientation of the
chart, and w as the real cube root of -1/Psi_2); the script uses them as printed. What the other assignment
or the other signs would give (in items 2 to 4) is the script's own check, not a statement of the paper.
Item 6 is the script's own computational convention.
1. The metric: g = Omega^-2 [Q/Sig (dt - p^2 ds)^2 - Sig/Q dr^2 - Sig/P dp^2 - P/Sig (dt + r^2 ds)^2],
   P = k + 2n p - eps p^2 + 2m p^3 - k p^4, Q = k - 2m r + eps r^2 - 2n r^3 - k r^4, Omega = 1 - p r,
   Sig = r^2 + p^2, signature (+---), m = R^3/8, n = 0.
2. The order of the two remaining constants: (k, eps) = (R^4, R^2/4 + R^6). Then P(0) = Q(R) = R^4 at the event.
   The other order (k, eps) = (R^2/4 + R^6, R^4) is also Ricci-flat with Psi_2 = -1/8, but it reproduces none of
   the printed optical values in any tetrad class: at R = 1 it gives Q(R) = 3/4, rho mu = 3/8, |B| = sqrt5 and the
   mass reading 4; at R = 2 the event lies where Q < 0 (r timelike), with mass reading 16.
3. The tetrad: l and n are the two repeated principal null directions, l.n = 1, and l is the one pointing to
   decreasing r (dr(l) < 0). The time orientation does not matter: both signs of dt(l) give every printed value.
   With dr(l) > 0 instead, rho, mu, Dw and Delta w change sign.
4. The orientation of the chart: dt^ds^dr^dp is positive. With the paper's rule eps(l,n,m,mbar) = -i and
   m = (E + iN)/sqrt2 this fixes N. With the opposite chart orientation tau and pi become their complex
   conjugates and N|B|, N log|Psi_2|, Re Nw, N log|B| and omega_scr(E) change sign; rho, mu, |B|, Psi_2, the
   phase slope -3, w, Dw, Delta w and the mass readings do not change.
5. w is the real cube root of -1/Psi_2; e^3 is the covector of the frame (U, e_1, E, N) with e^3(N) = 1.
6. For the conformal shift the script uses g -> e^{2f} g with l, n, m scaled by e^{-f}, f = 0 at the event; then
   tau -> tau - delta f and pi -> pi + deltabar f (the derivation is in a comment).

How to run it
From inside this folder: python3 accelerating_witnesses.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the inputs and conventions, each
computed value beside the printed value with the word AGREES or DIFFERS (exact comparison), the table of all
eight tetrad classes, the result for the other order of the constants, and the Python and SymPy versions, and
writes accelerating_witnesses.json beside itself. Exit code 0 if and only if every comparison AGREES.
Control: python3 accelerating_witnesses.py --mutate orientation_plus_i replaces the orientation rule
eps(l,n,m,mbar) = -i by +i; it must report DIFFERS (tau = (1 + i)/sqrt2 and N|B| = +2 at R = 1) and exit 1; its
JSON is written to the current working directory.

Versions of the reference run
Python 3.12.14 (main, Sep  3 2026, 03:46:19) [Clang 21.1.8 ]
SymPy 1.14.0

Run time
about 1.3 minutes on the reference run
