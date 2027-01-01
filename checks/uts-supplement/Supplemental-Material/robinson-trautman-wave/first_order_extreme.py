"""The first-order lower extreme of the Robinson-Trautman quadrupole wave: phi = 3 varpi (1 - x^2)(r/M - 1)/r^2.

Paper, appendix "Exact curvature-wave equations and their differential content", subsection "Explicit
higher-order source calculations" (the passage on the Robinson-Trautman metric family). With outgoing coordinates (u, r, theta, varphi), x = cos(theta),
Y = P_2(x), varpi = exp(-2u/M), f = eps varpi Y and the metric g_ur = -1,
g_uu = -e^{2f}(1 + Lap f) + 2 r f_u + 2M/r, angular part r^2 e^{-2f} dOmega^2, the script computes the
curvature of the affine lift (background plus eps times the first-order metric) to first order in eps,
checks that the first-order Ricci tensor vanishes, and evaluates the coefficient of eps in Psi_4 in the
outgoing principal tetrad of the background. Exact symbolic arithmetic.
The zero test of the Ricci components is made in the variable x = cos(theta) (theta = acos(x)),
where the components are algebraic, and every component that is not zero is printed.
"""
import json
import os
import sys

import sympy
from sympy import I, Matrix, Rational, S, acos, cos, diff, exp, simplify, sin, sqrt, symbols

u = symbols('u', real=True)
r, M = symbols('r M', positive=True)
th = symbols('theta', positive=True)
vp = symbols('varphi', real=True)
eps = symbols('epsilon_w', real=True)
xs = symbols('x', real=True)  # x = cos(theta), -1 < x < 1
X = [u, r, th, vp]
xc = cos(th)
# paper: "the even Robinson--Trautman quadrupole $Y=P_2(x)$ and the profile $\varpi(u)=e^{-2u/M}$"
Y = (3 * xc**2 - 1) / 2
varpi = exp(-2 * u / M)
f = eps * varpi * Y  # paper: "f=\epsilon_{\rm w}\varpi Y"


def lap_sphere(F):
    return simplify(diff(sin(th) * diff(F, th), th) / sin(th) + diff(F, vp, 2) / sin(th)**2)


# paper: "the metric family has angular metric $r^2e^{-2f}\dd\Omega^2$ and
#         g_{ur}=-1,\qquad g_{uu}=-e^{2f}(1+\Delta_\Omega f)+2r f_u+2M/r"
# choice: the displayed metric has signature (-+++); the computation uses g = -(displayed metric), the paper's
#         (+---) with l.n = 1, m.mbar = -1 ("In the signature and tetrad normalization of this paper").
g_full = -Matrix([[-exp(2 * f) * (1 + lap_sphere(f)) + 2 * r * diff(f, u) + 2 * M / r, -1, 0, 0],
                  [-1, 0, 0, 0],
                  [0, 0, r**2 * exp(-2 * f), 0],
                  [0, 0, 0, r**2 * exp(-2 * f) * sin(th)**2]])
# paper: "for a first-order vacuum perturbation $h_1$ in fixed coordinates the affine test metric is the
#         background metric plus $\epsilon_{\rm w}h_1$, with no second-order metric coefficient"
g0 = g_full.subs(eps, 0).applyfunc(simplify)
h1 = g_full.diff(eps).subs(eps, 0).applyfunc(simplify)
gi0 = simplify(g0.inv())
gi1 = (-gi0 * h1 * gi0).applyfunc(simplify)
n_ = 4


def gam(gi, gl):
    return [[[sum(gi[a, d] * (diff(gl[d, b], X[c]) + diff(gl[d, c], X[b]) - diff(gl[b, c], X[d])) for d in range(n_)) / 2
              for c in range(n_)] for b in range(n_)] for a in range(n_)]


G0 = [[[simplify(v) for v in row] for row in blk] for blk in gam(gi0, g0)]
G1a = gam(gi1, g0)
G1b = gam(gi0, h1)
G1 = [[[simplify(G1a[a][b][c] + G1b[a][b][c]) for c in range(n_)] for b in range(n_)] for a in range(n_)]


def riem_up(order):
    """R^a_bcd of the background (order 0) or its first-order part (order 1), for c < d."""
    out = {}
    for a in range(n_):
        for b in range(n_):
            for c in range(n_):
                for d in range(c + 1, n_):
                    if order == 0:
                        v = diff(G0[a][d][b], X[c]) - diff(G0[a][c][b], X[d])
                        v += sum(G0[a][c][e] * G0[e][d][b] - G0[a][d][e] * G0[e][c][b] for e in range(n_))
                    else:
                        v = diff(G1[a][d][b], X[c]) - diff(G1[a][c][b], X[d])
                        v += sum(G0[a][c][e] * G1[e][d][b] + G1[a][c][e] * G0[e][d][b]
                                 - G0[a][d][e] * G1[e][c][b] - G1[a][d][e] * G0[e][c][b] for e in range(n_))
                    out[(a, b, c, d)] = v
    return out


R0 = riem_up(0)
R1 = riem_up(1)


def full(Rd, a, b, c, d):
    if c == d:
        return S.Zero
    return Rd[(a, b, c, d)] if c < d else -Rd[(a, b, d, c)]


# Ricci tensors R_bd = R^a_bad of the background and at first order
Ric1 = Matrix(n_, n_, lambda b, d: simplify(sum(full(R1, a, b, a, d) for a in range(n_))))
Ric0 = Matrix(n_, n_, lambda b, d: simplify(sum(full(R0, a, b, a, d) for a in range(n_))))
v1_left = {'Ric0_%d%d' % (i, j): str(Ric0[i, j]) for i in range(n_) for j in range(n_) if Ric0[i, j] != S.Zero}
v1_left.update({'Ric1_%d%d' % (i, j): str(Ric1[i, j]) for i in range(n_) for j in range(n_) if Ric1[i, j] != S.Zero})


def in_x(e):
    # theta = acos(x) on 0 < theta < pi: cos(theta) = x, sin(theta) = sqrt(1 - x^2)
    return simplify(sympy.expand(simplify(e.subs(th, acos(xs)))))


res = {}
for name, Rc in (('Ric0', Ric0), ('Ric1', Ric1)):
    for i in range(n_):
        for j in range(n_):
            z = in_x(Rc[i, j])
            if z != S.Zero:
                res['%s_%d%d' % (name, i, j)] = str(z)
vac_ok = len(res) == 0


# lowered first-order Riemann: (g0 + eps h1)(R0 + eps R1) at order eps; vacuum at both orders, so this is the Weyl tensor
def Rlow1(a, b, c, d):
    return sum(g0[a, e] * full(R1, e, b, c, d) + h1[a, e] * full(R0, e, b, c, d) for e in range(n_))


def Rlow0(a, b, c, d):
    return sum(g0[a, e] * full(R0, e, b, c, d) for e in range(n_))


def contract(Rf, A, B, Cv, Dv):
    return sum(Rf(a, b, c, d) * A[a] * B[b] * Cv[c] * Dv[d]
               for a in range(n_) for b in range(n_) for c in range(n_) for d in range(n_)
               if A[a] != 0 and B[b] != 0 and Cv[c] != 0 and Dv[d] != 0)


# background outgoing principal tetrad (paper: "On a smoothly registered transverse tetrad"):
# choice: l = d_r, n = d_u - (1 - 2M/r) d_r / 2, m = (d_theta + i d_varphi / sin(theta)) / (sqrt2 r).
F0 = 1 - 2 * M / r
l = [S.Zero, S.One, S.Zero, S.Zero]
nv = [S.One, -F0 / 2, S.Zero, S.Zero]
m = [S.Zero, S.Zero, 1 / (sqrt(2) * r), I / (sqrt(2) * r * sin(th))]
mb = [S.Zero, S.Zero, 1 / (sqrt(2) * r), -I / (sqrt(2) * r * sin(th))]


def dot(A, B):
    return simplify(sum(g0[i, j] * A[i] * B[j] for i in range(4) for j in range(4)))


assert dot(l, nv) == 1 and dot(m, mb) == -1 and dot(l, l) == 0 and dot(nv, nv) == 0 and dot(l, m) == 0 and dot(nv, m) == 0
# Weyl sign (paper: "the Weyl sign by $\Psi_2=-M/r^3$ in Schwarzschild"): Psi_2 = s C(l,m,mbar,n), fixed on the background
C0_lmmn = simplify(contract(Rlow0, l, m, mb, nv))
s_w = simplify((-M / r**3) / C0_lmmn)
assert s_w in (S.One, -S.One)
# background Psi_3, Psi_4 vanish, so the first-order Psi_4 does not depend on the first-order tetrad change
P3_0 = simplify(s_w * contract(Rlow0, l, nv, mb, nv))
P4_0 = simplify(s_w * contract(Rlow0, nv, mb, nv, mb))
assert P3_0 == S.Zero and P4_0 == S.Zero
Psi4_1 = simplify(s_w * contract(Rlow1, nv, mb, nv, mb))
# paper: "The signed first-order lower extreme is $\phi=3\varpi(1-x^2)(r/M-1)/r^2$."
phi_paper = 3 * varpi * (1 - xc**2) * (r / M - 1) / r**2
psi_ok = simplify(Psi4_1 - phi_paper) == S.Zero
ok = psi_ok and vac_ok
verdict = 'AGREES' if ok else 'DIFFERS'
ratio = simplify(Psi4_1 / phi_paper)
computed = {'first_order_Psi4': str(Psi4_1), 'ratio_to_paper': str(ratio), 'Psi4_equals_phi': bool(psi_ok),
            'first_order_vacuum': bool(vac_ok), 'ricci_components_not_zero_in_x': res,
            'ricci_components_left_by_theta_simplify': v1_left, 'weyl_sign_s': str(s_w)}
paper = {'phi': str(phi_paper)}
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(paper, sort_keys=True))
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'first_order_extreme.json'), 'w', encoding='utf-8') as fh:
    json.dump({'computed': computed, 'manuscript': paper, 'verdict': verdict,
               'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
