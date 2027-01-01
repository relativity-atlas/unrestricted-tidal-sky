charged-spin-reading
====================

What the script computes
On the positive-mass, NUT-free charged (A)dS branch with s = r + i y and w = s/M^(1/3), the script
computes the reading K from the stated metric polynomials, and then J = -|w|^2 (grad v)^2 + K v^2 +
lambda v^4 with v = Im w.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'An aligned matter comparison':
    J=-|w|^2(\nabla v)^2+Kv^2+\lambda_\Lambda v^4=a^2M^{-4/3}.

How to run it
From inside this folder: python3 spin_reading.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the computed value, the
value stated in the paper, the word AGREES or DIFFERS (the result of an exact comparison), and the
Python and SymPy versions, and writes spin_reading.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
below 0.01 minutes (under one second) on the reference run
