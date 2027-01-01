matched-kerr-gradients
======================

What the script computes
For the plane-exchanged member of the non-accelerating vacuum family (m_0 = 0, n_0 = 1, c = i,
epsilon = -1, k_0 = 1/4) and for Kerr with M = 1, a^2 = 1/4, r = 4, cos(theta) = -1/2, the script
computes the curvature coordinate w and the three scalar products of the gradients of Re w and Im
w, exactly, and compares them with the stated values.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Which type-D geometries pass the two tests?', subsection 'The
two-coordinate family and its principal planes':
    At $w=4+i/4$ the two curvature coordinates and all three scalar products of their gradients
    agree with those at a matched Kerr event: with $M=1$, $a^2=1/4$, $r=4$ and $\cos\theta=-1/2$ on
    Kerr, both geometries have $w=4+i/4$, squared gradients $-132/257$ of $\Real w$ and $-3/257$ of
    $\Imag w$, and zero mixed product.

How to run it
From inside this folder: python3 gradient_match.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the computed value, the
value stated in the paper, the word AGREES or DIFFERS (the result of an exact comparison), and the
Python and SymPy versions, and writes gradient_match.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
below 0.01 minutes (under one second) on the reference run
