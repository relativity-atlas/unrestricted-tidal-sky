bianchi-ix
==========

What the script computes
In the six variables (n1, n2, n3, h1, h2, h3) of diagonal vacuum Bianchi IX the script builds the orthonormal
frame with [e_j, e_k] = +n_i e_i and [e_0, e_i] = -h_i e_i, its curvature, the vacuum evolution, the electric and
magnetic Weyl parts and the self-dual eigenvalues Q_i, and evaluates at the stated strict type-I base point every
printed quantity of the paragraph: Q(x_0), rank DY, DY(v), D psi-ddot(v), D Re I(v), the matched variation of
(Re I, Im I), the unit time-shift variation, their determinant, and det D(Y, Re I). The statements it
checks are the four listed below.

The convention
The paper states the convention. The script keeps the three signs (electric part, orientation, Weyl scalars) as
switches: of their eight combinations exactly one class reproduces all printed values at once, and it is the one
the paper states; the script runs in that convention, fixed and documented at its top:
    The printed values hold when the self-dual eigenvalues are Q_i = -E_ii + i B_ii with
    E_ij = C(e_0,e_i,e_0,e_j), the Weyl tensor with all indices down taken in the signature (+---) of the
    paper, and B_ij = epsilon_i^{kl} D_k K_lj with epsilon_123 = +1 as stated; equivalently, Q_i = E_ii + i B_ii
    with E_ij formed from the Weyl tensor in the opposite signature (-+++).

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Wave-source recovery and limitations of extreme-only evolution', subsection
'Limitations of extreme-only development':
    At a strict-I base point the existing calculation gives $\operatorname{rank}DY=5$.
    [...]
    DY(v)=0,\qquad D\ddot\psi(v)=55397-56871i
    [...]
    Their determinant is $-4606125$.
    [...]
    Conversely $\det D(Y,\Real I)=15495/4$ there

How to run it
From inside this folder: python3 bianchi_ix_convention.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints each computed value, the value
stated in the paper, AGREES or DIFFERS per quantity and for the whole (the result of exact comparisons), and the
Python and SymPy versions, and writes bianchi_ix_convention.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
0.01 minutes (about 0.6 seconds) on the reference run
