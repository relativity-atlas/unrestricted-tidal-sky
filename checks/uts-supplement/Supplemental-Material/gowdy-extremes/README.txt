gowdy-extremes
==============

What the script computes
From the polarized Gowdy metric and the stated frame, the script computes the two real extremes
Psi_0 and Psi_4, imposes the stated vacuum equations, and tests the displayed relation for both
signs s = +1, -1 as an identity in the remaining free jet.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Exact curvature-wave equations and their differential content', subsection
'Restricted closure in polarized Gowdy':
    and the frame contractions of the curvature give \[
    -4e^{2B}\psi_s=\partial_sw_s+(t^{-1}-2\partial_sB)w_s . \]

How to run it
From inside this folder: python3 gowdy_extremes.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the computed value, the
value stated in the paper, the word AGREES or DIFFERS (the result of an exact comparison), and the
Python and SymPy versions, and writes gowdy_extremes.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
0.1 minutes (about 6.0 seconds) on the reference run
