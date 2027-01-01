bivector-divergences
====================

What the script computes
On Kerr (Boyer-Lindquist coordinates, Kinnersley tetrad, U = l ^ n and *U = i m ^ mbar as the paper states) the
script computes the divergences delta_F U and delta_F(*_F U) in the conventions of the paper (g_F = -g,
delta_F = -div, *_F = -*, contractions in g_F), with w = (r - i a cos(theta))/M^(1/3), and compares both with the
two displayed lines, together with the ordered incidence of the gradients.

The convention
The paper states that the divergence is contracted on the first index of the bivector. The script keeps that index
(first or second) and the sign in delta_F = -div as switches: of the four combinations exactly one class reproduces
both displayed lines, and it is the one the paper states; the script runs in that convention, fixed and documented
at its top:
    The two displayed lines hold with delta_F = -div as stated when the divergence contracts the derivative
    with the first index of the bivector, (div F)_a = nabla^b F_ba, indices moved with g_F.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Which type-D geometries pass the two tests?', subsection 'The
two-coordinate family and its principal planes':
    \delta_F U_{\rm FS}&=\frac{2\Real w}{|w|^2}
           \left[U_{\rm FS}(\dd\Real w)+(\star_F U_{\rm FS})(\dd\Imag w)\right],\\
    \delta_F(\star_F U_{\rm FS})&=\frac{2\Imag w}{|w|^2}
           \left[U_{\rm FS}(\dd\Real w)+(\star_F U_{\rm FS})(\dd\Imag w)\right].

How to run it
From inside this folder: python3 bivector_divergence_convention.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints each computed value, the value
stated in the paper, AGREES or DIFFERS per line and for the whole (the result of exact comparisons), and the
Python and SymPy versions, and writes bivector_divergence_convention.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
0.1 minutes (about 6 seconds) on the reference run
