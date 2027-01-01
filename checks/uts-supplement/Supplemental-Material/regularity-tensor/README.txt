regularity-tensor
=================

What the script computes
At one event, in an orthonormal frame adapted to the principal null tetrad, the script builds the
general type-D Weyl tensor (only Psi_2 = a + i b nonzero), the Hodge star with eps(l, n, m, mbar) =
-i, the star *_F = -*, the metric g_F = -g, the tensor Q = (Im Psi_2) C + (Re Psi_2) *_F C and the
bivector U = l ^ n, and compares Q(e, e) with the display for a generic vector e.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Which type-D geometries pass the two tests?', subsection 'The
two-coordinate family and its principal planes':
    Their tensor $Q=(\Imag\Psi_2)C+(\Real\Psi_2)\star_F C$, with $C$ the Weyl tensor (this is the
    regularity tensor $Q$ above), satisfies, on a vector $e$, \[ Q(e,e)=3|\Psi_2|^2\left[U_{\rm
    FS}(e)\otimes(\star_F U_{\rm FS})(e)+(\star_F U_{\rm FS})(e)\otimes U_{\rm FS}(e)\right]. \]

How to run it
From inside this folder: python3 regularity_tensor.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the computed value, the
value stated in the paper, the word AGREES or DIFFERS (the result of an exact comparison), and the
Python and SymPy versions, and writes regularity_tensor.json beside itself with the same content.

Versions of the reference run
Python 3.13.15 (main, Aug 14 2026, 15:24:40) [Clang 22.1.3 ]
SymPy 1.14.0

Run time
0.05 minutes (about 3.0 seconds) on the reference run
