robinson-trautman-wave
======================

What the script computes
From the stated Robinson-Trautman metric family with f = epsilon varpi Y, Y = P_2(cos theta), varpi
= exp(-2u/M), the script forms the affine lift (background plus epsilon times the first-order
metric), checks that the background and first-order Ricci tensors vanish, and computes the
first-order Psi_4 in the outgoing principal tetrad of the Schwarzschild background.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Exact curvature-wave equations and their differential content', subsection
'Explicit higher-order source calculations':
    The metric supplies an exactly linearized vacuum wave [...] The signed first-order lower
    extreme is $\phi=3\varpi(1-x^2)(r/M-1)/r^2$.

How to run it
From inside this folder: python3 first_order_extreme.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the computed value, the
value stated in the paper, the word AGREES or DIFFERS (the result of an exact comparison), and the
Python and SymPy versions, and writes first_order_extreme.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
0.02 minutes (about 1.2 seconds) on the reference run
