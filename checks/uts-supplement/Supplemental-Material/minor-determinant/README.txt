minor-determinant
=================

What the script computes
In the symmetric transverse frame the linear part of the eighteen Newman-Penrose Ricci identities
in the sixteen unknowns u_ac = e_a(b_c), with the metric, frame, Psi_2, Psi_0, their gradients and
Hessians and b held fixed, is a matrix M(zeta). The script builds M(zeta) from b = (lambda, -sigma,
nu, -kappa), 3A = d log Psi_2 + zeta b and 4C = A - d log Psi_0 - 3b/zeta, checks its rank (13) and
the three zeta-independent two-forms in its kernel, and computes the determinant of the stated 13 x
13 minor exactly over Q(zeta).

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Connection freedom and the optical rate', subsection 'Bianchi
reconstruction and Ricci rank certificate':
    the $13\times13$ minor on the Ricci rows (a)--(g), (i), (j), (k), (n), (o), (p) and the
    unknowns $u_{ac}$ [...] has determinant $(\zeta^2-9)^7/(2^8\,3^{10}\zeta^4)\ne0$.

How to run it
From inside this folder: python3 ricci_minor.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the computed value, the
value stated in the paper, the word AGREES or DIFFERS (the result of an exact comparison), and the
Python and SymPy versions, and writes ricci_minor.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
0.01 minutes (about 0.6 seconds) on the reference run
