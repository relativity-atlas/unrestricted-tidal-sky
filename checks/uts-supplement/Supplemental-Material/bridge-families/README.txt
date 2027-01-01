bridge-families
===============

What the script computes
From the time-symmetric initial data h = u^4 delta, K = 0 of the paper, with
u = 1 + 1/r + epsilon (x^2 - y^2)(1 + r^-5) + d (x^2 - y^2)(z - 1), d = epsilon or epsilon^2, the script computes
at the marked point p = (0, 0, 1): that u is harmonic (the vacuum constraints hold), the Weyl scalars
Psi_0 ... Psi_4 and zeta = Psi_0/Psi_2 in the symmetric transverse frame, and from the first derivatives of the
Ricci tensor of h: lambda in b = (lambda, -lambda, 0, 0), dzeta(l), X(l) and the vanishing of the other slots.
It then writes epsilon = 3 tau^2/(4(1 + tau^4)), checks that the principal quartic has the roots +-i tau, +-i/tau,
and computes the bending and the shear of the four principal rays exactly, for the unit-energy rays L = U + u-hat
with screen orthogonal to U and, separately, in the frame l' = l + zbar m + z mbar + |z|^2 n, m' = m + z n of the
paper's rate appendix, and takes their leading terms in tau. It compares every value with the printed one,
including the orders in |zeta| stated in the proposition and the boost factor 2 between the two frames.

The statement of the paper it supports
The Unrestricted Tidal Sky, proposition "Transition . visibility" and the paragraph "Event data of the pair":
    Take the time-symmetric vacuum initial data \(h=u^4\delta\), \(K_{ij}=0\) with \[
    u=1+1/r+\epsilon(x^2-y^2)(1+r^{-5})+d(x^2-y^2)(z-1),\qquad d\in\{\epsilon,\epsilon^2\},
    \] at the marked point \(p=(0,0,1)\) [...]
    \Psi=\left(-\frac{\epsilon}{4},0,-\frac1{32},0,-\frac{\epsilon}{4}\right),\qquad \zeta=8\epsilon [...]
    \epsilon=\frac{3\tau^2}{4(1+\tau^4)}. [...] These refer to the unit-energy rays $L=U+\hat u$ of the registered
    observer $U=(l+n)/\sqrt2$, where $\hat u$ is the unit spatial direction of the ray and the screen leg is
    orthogonal to $U$.
with the table (lambda = 3 sqrt2 d/(128 epsilon^2 - 18), dzeta(l) = -dzeta(n) = sqrt2 d/2,
X(l) = -X(n) = sqrt2 (256 epsilon^2 + 9) d/(6(64 epsilon^2 - 9)), largest bending sqrt2 tau/16 and
3 sqrt2 tau^3/64, shear modulus 3 tau^2/8 and 9 tau^4/32) and the sentence "In the frame $l'$, $m'=m+zn$ of
Appendix~\ref{app:rate}, the leading bending and shear moduli are $(\sqrt2/32)\tau$ and $(5\sqrt2/32)\tau^2$ for
$d=\epsilon$, and $(3\sqrt2/128)\tau^3$ and $(15\sqrt2/128)\tau^4$ for $d=\epsilon^2$."

Conventions
1. Route: on the time-symmetric vacuum slice the Weyl tensor is purely electric, C(U,e_i,U,e_j) = -Ric(h)_ij and
   C(e_i,e_j,e_k,e_l) = -Riem(h)_ijkl (signature +---); the curl of the electric part vanishes at p (checked), so
   the first derivative of the Weyl tensor along U vanishes at p and every quantity at p is a spatial derivative
   computed from h. No time evolution is needed.
2. Weyl sign Psi_2 = -C(l,m,mbar,n); the sign Psi_2 = -M/r^3 on Schwarzschild is printed in the paper (appendix
   "Connection freedom and the optical rate", subsection "Bianchi reconstruction and Ricci rank certificate");
   checked on the epsilon = 0 member (Schwarzschild, M = 2, areal radius 4, Psi_2 = -1/32).
3. Frame, printed in the paper (section "A differential atlas of vacuum speciality"): U = unit normal of the
   slice (it is the canonical observer, since the magnetic part vanishes there),
   l = (U + Z)/sqrt2 and n = (U - Z)/sqrt2 with Z the eigenvector of the isolated eigenvalue pointing outward
   (+z) at p, m = (e_1 + i e_2)/sqrt2 with e_1, e_2 the eigenvectors along x and y. The script also runs the
   other three choices (not gated): with Z inward, lambda, dzeta(l) and X(l) change sign; with
   m = (e_2 + i e_1)/sqrt2, Psi_0 = Psi_4 = +epsilon/4 and zeta = -8 epsilon, and lambda, dzeta(l), X(l) change
   sign again. Only the stated choice reproduces every printed sign.
   Orientation (the script's own statement, consistent with the paper's rule eps(l,n,m,mbar) = -i):
   For it eps(l,n,m,mbar) = i eps(U,e_1,e_2,e_3),
   so the paper's rule eps(l,n,m,mbar) = -i requires the orientation in which (U, d_x, d_y, d_z) is negative.
4. Bending of a ray = |g(m_L, nabla_L L)| and shear = |g(m_L, nabla_{m_L} L)|, L = U + u-hat, m_L a unit complex
   screen leg orthogonal to U and L. The four principal rays have equal leading moduli, so "largest" and "modulus"
   agree with each ray's value.
5. Frame l': near pair l' = l + zbar m + z mbar + |z|^2 n, m' = m + z n with z = +-i tau; far pair the same with
   (l, n, m, mbar) replaced by (n, l, mbar, m). Then l' = ((1 + tau^2)/sqrt2) L, so the bending is multiplied by
   f^2 = 2/(1 + tau^2)^2 -> 2 on passing to L. The leading bending is -X(l)/(4z) on the near pair; on the far pair
   it is -X(n)/(4z) in this frame and X(n)/(4z) if the far frame keeps the chirality of m (moduli unchanged).

How to run it
From inside this folder: python3 bridge_families.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the inputs and conventions, each
computed value beside the printed value with the word AGREES or DIFFERS (exact comparison), and the Python and
SymPy versions, and writes bridge_families.json beside itself. Exit code 0 if and only if every comparison
AGREES.
Control: python3 bridge_families.py --mutate unit_energy_off evaluates the gate on the frame ray l' instead of the
unit-energy ray L = U + u-hat (boost factor set to 1); it must report DIFFERS (largest bending sqrt2 tau/32
instead of sqrt2 tau/16) and exit 1; its JSON is written to the current working directory.

Versions of the reference run
Python 3.12.14 (main, Sep  3 2026, 03:46:19) [Clang 21.1.8 ]
SymPy 1.14.0

Run time
about 6 seconds on the reference run
