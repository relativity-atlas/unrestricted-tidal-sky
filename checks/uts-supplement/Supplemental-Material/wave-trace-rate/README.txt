wave-trace-rate
===============

What the script computes
From the static vacuum seed g = r^(-4/7) dt^2 - dr^2 - r^(6/7) dy^2 - r^(12/7) dv^2 and the stated
frame, the script computes q = Psi_2, e = Psi_0 = Psi_4, b and zeta, and evaluates the normal rate
of the wave trace for the stated half-curl (f_01 = f_23 = alpha, all other independent components
zero) at r = 1.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Realizing the six curvature variations in vacuum', subsection
'A wave reading one derivative later':
    At \(r=1\) choose \(f_{01}=f_{23}=\alpha\) with all other independent components zero and
    \(\alpha\) small and real. [...] \delta_\ast N(\Box e)=\frac{1040}{1029}\alpha

How to run it
From inside this folder: python3 wave_rate.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the computed value, the
value stated in the paper, the word AGREES or DIFFERS (the result of an exact comparison), and the
Python and SymPy versions, and writes wave_rate.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
0.05 minutes (about 3.0 seconds) on the reference run
