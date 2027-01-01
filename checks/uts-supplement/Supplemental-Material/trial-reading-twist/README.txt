trial-reading-twist
===================

What the script computes
The two lines of the display on the trial reading K_trial and the imaginary twist on the regular expanding charged
accelerating chart. With Omega, s, T_PD and Psi_2 as the paper states them, the twist omega(Z_s) is expressed
through N_s = g(Z_s, Z_s) by the chiral balance relation, N_s being kept as an arbitrary smooth complex function of
(r, y). Both lines are then tested as exact identities in r, y, alpha_PD, q, the complex mass parameter, Lambda and
the arbitrary function: dK_trial against -Im omega(Z_s) + q^2 (T_PD - 1) d|s|^(-2), and d Im omega(Z_s) against
q^2 dT_PD ^ d|s|^(-2) and against 4 alpha_PD q^2 (r^2 - y^2)/(r^2 + y^2)^2 dr ^ dy. Real parts are taken by complex
conjugation and every zero test is an exact cancellation.

Definitions the script spells out
The script uses these definitions explicitly, marked in its comments as "definition used"; where the paper
states them, the paper's wording governs: N_s = g(Z_s, Z_s) for the
aligned spinor amplitude s and its divergence Z_s in the same chirality; the chiral balance relation
-dN_s + i omega(Z_s) = 2 s (Psi_2 + Lambda/3) ds; and that this relation holds on the chart with the positive
orientation of dtau ^ dsigma ^ dr ^ dy.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'An aligned matter comparison' (acceleration):
    \dd K_{\rm trial}&=-\Imag\omega(Z_s)+q^2(T_{\rm PD}-1)\dd|s|^{-2},\\
    \dd\Imag\omega(Z_s)&=q^2\dd T_{\rm PD}\wedge\dd|s|^{-2} =\frac{4\alpha_{\rm PD}q^2(r^2-y^2)}{(r^2+y^2)^2}\dd r\wedge\dd y.

How to run it
From inside this folder: python3 trial_twist.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the computed values, the values stated
in the paper, AGREES or DIFFERS for each equality and for the whole (the result of exact comparisons), and the
Python and SymPy versions, and writes trial_twist.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
0.02 minutes (about 1.2 seconds) on the reference run
