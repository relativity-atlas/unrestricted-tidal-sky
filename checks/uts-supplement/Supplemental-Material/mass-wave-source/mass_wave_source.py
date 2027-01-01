"""The mass x wave second-order source of the lower extreme equation on the Robinson-Trautman wave.

Paper 'The Unrestricted Tidal Sky'. Appendix passage
on the Robinson-Trautman quadrupole wave:
  S_full = (3 delta M / (2 r^4)) varpi' (d_theta^2 - cot(theta) d_theta) Y,
and the table entry S_full = -27/1024 for mass x wave at M = 1, r = 4, x = 1/2, u = 0 (per unit variation).

"Direct differentiation of the full wave operator" with the wave profile held fixed: on the Schwarzschild
background the lower extreme operator T_0(M) is differentiated with respect to the mass M while the first-order
lower extreme phi is held fixed; the mixed (delta M x wave) coefficient of T(M + delta M) Psi_4 = 0 then gives
T_0 Psi_4^(mixed) = -delta M (d_M T_0) phi, the source S_full. Exact symbolic arithmetic.
"""
import json
import os
import sys

import sympy
from sympy import I, Matrix, Rational, S, conjugate, cos, cot, diff, exp, simplify, sin, sqrt, symbols

u, r, th, ph = symbols('u r theta phi', real=True)
M, Mw, dM = symbols('M M_w deltaM', positive=True)
X = [u, r, th, ph]
F = 1 - 2 * M / r
# paper: "g_{ur}=-1,\qquad g_{uu}=-e^{2f}(1+\Delta_\Omega f)+2r f_u+2M/r" with angular metric
#   "$r^2e^{-2f}\dd\Omega^2$"; on the background f = 0.
# choice (stated): the paper's signature (+---) (paper: "Use signature \((+---)\)") is obtained as g = -(displayed
#   metric); the background tetrad is the outgoing Kinnersley tetrad l = d_r, n = d_u - (F/2) d_r,
#   m = (d_theta + i/sin(theta) d_phi)/(sqrt(2) r), F = 1 - 2M/r.
g = Matrix([[F, 1, 0, 0], [1, 0, 0, 0], [0, 0, -r**2, 0], [0, 0, 0, -r**2 * sin(th)**2]])
gi = simplify(g.inv())
l = [S.Zero, S.One, S.Zero, S.Zero]
n = [S.One, -F / 2, S.Zero, S.Zero]
m = [S.Zero, S.Zero, 1 / (sqrt(2) * r), I / (sqrt(2) * r * sin(th))]
mb = [conjugate(x) for x in m]


def dot(A, B):
    return simplify(sum(g[i, j] * A[i] * B[j] for i in range(4) for j in range(4)))


assert dot(l, l) == 0 and dot(n, n) == 0 and dot(l, n) == 1 and dot(m, mb) == -1 and dot(m, m) == 0
assert dot(l, m) == 0 and dot(n, m) == 0
Gam = [[[simplify(sum(gi[a, d] * (diff(g[d, b], X[c]) + diff(g[d, c], X[b]) - diff(g[b, c], X[d]))
                      for d in range(4)) / 2) for c in range(4)] for b in range(4)] for a in range(4)]


def low(V):
    return [sum(g[a, b] * V[b] for b in range(4)) for a in range(4)]


def nabla_low(V):
    """(nabla_b V_a) as a 4x4 array [a][b] for the covector V_a = g_ab V^b."""
    Vl = low(V)
    return [[simplify(diff(Vl[a], X[b]) - sum(Gam[c][a][b] * Vl[c] for c in range(4))) for b in range(4)]
            for a in range(4)]


def contract(Na, A, B):
    """A^a B^b nabla_b V_a."""
    return simplify(sum(A[a] * B[b] * Na[a][b] for a in range(4) for b in range(4)))


Nl, Nn, Nm = nabla_low(l), nabla_low(n), nabla_low(m)
# Newman-Penrose spin coefficients (Newman and Penrose 1962, signature (+---))
rho = contract(Nl, m, mb)
tau = contract(Nl, m, n)
mu = simplify(-contract(Nn, mb, m))
pii = simplify(-contract(Nn, mb, l))
eps = simplify((contract(Nl, n, l) - contract(Nm, mb, l)) / 2)
gam = simplify((contract(Nl, n, n) - contract(Nm, mb, n)) / 2)
alp = simplify((contract(Nl, n, mb) - contract(Nm, mb, mb)) / 2)
bet = simplify((contract(Nl, n, m) - contract(Nm, mb, m)) / 2)
# paper: "Fix ... the Weyl sign by $\Psi_2=-M/r^3$ in Schwarzschild"
Psi2 = -M / r**3


def dd(V, f):
    return sum(V[a] * diff(f, X[a]) for a in range(4))


# definition used: "F_3&=\delta+4\beta-\tau,&F_3\Psi_4&=-3q\nu, &" and
#   "F_4&=D+4\varepsilon-\rho,&F_4\Psi_4&=-3q\lambda ." (q = Psi_2: "F_1\Psi_0&=3q\kappa")
# definition used: "For the lower extreme define
#   $d_3=\bar\delta-\bar\tau+\bar\beta+3\alpha+4\pi$ and $d_4=\Delta+3\gamma-\bar\gamma+4\mu+\bar\mu$"
# definition used: "let $\Op_0=d_{40}F_{40}-d_{30}F_{30}-3q_0$" (the lower operator with
#   coefficients on the background; the paper's T_0, paper: "the lower Teukolsky operator with all coefficients
#   evaluated on the background")
def T0(f):
    F4f = dd(l, f) + 4 * eps * f - rho * f
    F3f = dd(m, f) + 4 * bet * f - tau * f
    d4 = dd(n, F4f) + (3 * gam - conjugate(gam) + 4 * mu + conjugate(mu)) * F4f
    d3 = dd(mb, F3f) + (-conjugate(tau) + conjugate(bet) + 3 * alp + 4 * pii) * F3f
    return d4 - d3 - 3 * Psi2 * f


# paper: "the even Robinson--Trautman quadrupole $Y=P_2(x)$ and the profile $\varpi(u)=e^{-2u/M}$"
# paper: "The signed first-order lower extreme is $\phi=3\varpi(1-x^2)(r/M-1)/r^2$."
# The profile and phi are held fixed (their mass written M_w) while the operator's mass M is varied
# (paper: "Hold the wave profile fixed when varying the operator.").
x = cos(th)
varpi_w = exp(-2 * u / Mw)
phi = 3 * varpi_w * (1 - x**2) * (r / Mw - 1) / r**2
assert simplify(T0(phi).subs(Mw, M)) == S.Zero  # phi solves the background lower equation (a consistency check)
S_full = simplify((-dM * diff(T0(phi), M)).subs(Mw, M))
# paper: "S_{\rm full}=\frac{3\delta M}{2r^4} \varpi'(\partial_\theta^2-\cot\theta\,\partial_\theta)Y ."
varpi = exp(-2 * u / M)
Y = (3 * x**2 - 1) / 2
S_paper = Rational(3, 2) * dM / r**4 * diff(varpi, u) * (diff(Y, th, 2) - cot(th) * diff(Y, th))
same = simplify(S_full - S_paper) == S.Zero
# paper: table row "Mass $\times$ wave&$-27/1024$&$0$&$-27/1024$" at M=1, r=4, x=1/2, u=0
pt = {M: 1, r: 4, th: sympy.acos(Rational(1, 2)), u: 0, dM: 1}
S_pt = simplify(S_full.subs(pt))
same_pt = simplify(S_pt - Rational(-27, 1024)) == S.Zero
verdict = 'AGREES' if (same and same_pt) else 'DIFFERS'
computed = {'S_full': str(S_full), 'S_full_at_table_point': str(S_pt),
            'spin_coefficients': {'rho': str(rho), 'tau': str(tau), 'mu': str(mu), 'pi': str(pii), 'epsilon': str(eps),
                                  'gamma': str(gam), 'alpha': str(alp), 'beta': str(bet)}}
manuscript = {'S_full': str(simplify(S_paper)), 'S_full_at_table_point': '-27/1024'}
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(manuscript, sort_keys=True))
print('display', 'AGREES' if same else 'DIFFERS')
print('table point', 'AGREES' if same_pt else 'DIFFERS')
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'mass_wave_source.json'), 'w', encoding='utf-8') as fh:
    json.dump({'computed': computed, 'manuscript': manuscript, 'verdict': verdict, 'python': sys.version,
               'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
