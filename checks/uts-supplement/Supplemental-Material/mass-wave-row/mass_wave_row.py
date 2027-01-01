r"""The mass x wave row of the second-order source table and the mixed Einstein component (G_2)_uu.

Paper 'The Unrestricted Tidal Sky', appendix "Exact curvature-wave equations and their differential content",
subsection "Explicit higher-order source calculations":
  table row  "Mass $\times$ wave&$-27/1024$&$0$&$-27/1024$\\"   (columns S_full, T_0 Q_2, -S_G[G_2])
  "The mixed Einstein component on the affine lift is $(G_2)_{uu}=6\,\delta M \varpi'Y/r^2$. Its $nn$
   projection is the only surviving source slot."
Definitions used, all quoted from the same subsection:
  metric: "g_{ur}=-1, g_{uu}=-e^{2f}(1+\Delta_\Omega f)+2r f_u+2M/r, f=\epsilon_w\varpi Y", "angular metric
    $r^2e^{-2f}\dd\Omega^2$", "in the signature $(+---)$ of this paper the metric is their negative";
  "$Y=P_2(x)$ and the profile $\varpi(u)=e^{-2u/M}$", "$x=\cos\theta$";
  affine lift: "for a first-order vacuum perturbation $h_1$ in fixed coordinates the affine test metric is the
    background metric plus $\epsilon_{\rm w}h_1$, with no second-order metric coefficient";
  mass row: "Hold the wave profile fixed when varying the operator"; "In the mass row the perturbed tetrad is the
    outgoing Kinnersley tetrad of the perturbed mass $M+\delta M$"; the wave direction "is $l=\partial_r$,
    $n=\partial_u-\tfrac12g_{uu}\partial_r$ [...], $m=e^{f}m_0$ [...], rotated about $l$ until
    $\Psi_1=\Psi_3=0$ at first order";
  operator: "$\mathsf F_3=\delta+4\beta-\tau$ and $\mathsf F_4=D+4\epsilon-\rho$ [...] $\mathsf d_3=\bar\delta-
    \bar\tau+\bar\beta+3\alpha+4\pi$ and $\mathsf d_4=\Delta+3\gamma-\bar\gamma+4\mu+\bar\mu$; the lower
    Teukolsky operator is $\mathsf d_4\mathsf F_4-\mathsf d_3\mathsf F_3-3\Psi_2$";
  "$Q_2$ for the quadratic coefficient of its full $\Psi_4$"; "Mixed parameter coefficients are per unit
    variation"; "$S_{\rm full}$ the full second-order source of the lower extreme equation" (the mixed coefficient
    -T^{[1]}Psi_4^{[1]} of the recursion "At second order the source is $-T_i^{[1]}\Psi_i^{[1]}$");
  "$\mathcal S_G$ the background source operator acting on the Einstein tensor, normalized so that
    $\mathsf T_0\Psi_4^{[1]}=\mathcal S_G[G^{[1]}]$ for a first-order perturbation"; "they are related by
    $S_{\rm full}-\mathsf T_0Q_2=-\mathcal S_G[G_2]$".
Definition used (not printed in the paper): the structure of S_G is Teukolsky's source for the lower extreme
(Teukolsky 1973, Astrophys. J. 185, 635, Eq. (2.15)) with T_ab replaced by the Einstein tensor; its overall factor
1/2 is the one the paper's normalization fixes, and the script checks that normalization on a generic non-vacuum
first-order perturbation. Ricci tensor R_bd = R^a_{bad}, G_ab = R_ab - g_ab R/2.
The third column is computed twice: from the printed relation and from S_G applied to G_2.
Option --mutate: a must-fail control that contracts the Riemann tensor on its first and fourth slots in the
Ricci tensor (R_bd = R^a_{bda}), which flips the Einstein tensor. Exact arithmetic throughout.
"""
import json
import os
import sys

import sympy
from sympy import (Function, I, Rational, S, cos, cot, diff, exp, expand, pi, simplify, sin, sqrt, symbols)

MUTATE = '--mutate' in sys.argv[1:]
u, r, th, ph = symbols('u r theta phi', real=True)
M = symbols('M', positive=True)
dM, eps = symbols('deltaM epsilon_w', real=True)
X = [u, r, th, ph]


def lap_omega(F):
    return diff(sin(th) * diff(F, th), th) / sin(th) + diff(F, ph, 2) / sin(th)**2


def metric(Mtot, f, extra_uu=S.Zero, aniso=S.Zero):
    """paper signature (+---): the negative of the displayed components; affine lift (first order in f).
    extra_uu and aniso (a trace-free angular part) are used only for the non-vacuum normalization check."""
    guu_bg = 1 - 2 * Mtot / r
    guu_1 = 2 * f + lap_omega(f) - 2 * r * diff(f, u) + extra_uu       # -(linear part of the displayed g_uu)
    ang = -r**2 * (1 - 2 * f)                                          # -(r^2 e^{-2f}) to first order
    g = sympy.zeros(4, 4)
    g[0, 0] = guu_bg + guu_1
    g[0, 1] = g[1, 0] = 1
    g[2, 2] = ang - r**2 * aniso
    g[3, 3] = (ang + r**2 * aniso) * sin(th)**2
    return g


def inverse(g):
    gi = sympy.zeros(4, 4)
    gi[0, 1] = gi[1, 0] = 1
    gi[1, 1] = -g[0, 0]
    gi[2, 2] = 1 / g[2, 2]
    gi[3, 3] = 1 / g[3, 3]
    assert all(expand(x) == 0 for x in (g * gi - sympy.eye(4)))
    return gi


def geometry(g):
    gi = inverse(g)
    n = 4
    G = [[[sum(gi[a, d] * (diff(g[d, b], X[c]) + diff(g[d, c], X[b]) - diff(g[b, c], X[d])) for d in range(n)) / 2
           for c in range(n)] for b in range(n)] for a in range(n)]
    Rup = {}
    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in range(n):
                    # paper: R^a_{bcd} = d_c Gamma^a_{db} - d_d Gamma^a_{cb} + Gamma^a_{ce}Gamma^e_{db} - Gamma^a_{de}Gamma^e_{cb}
                    Rup[(a, b, c, d)] = (diff(G[a][d][b], X[c]) - diff(G[a][c][b], X[d])
                                         + sum(G[a][c][k] * G[k][d][b] - G[a][d][k] * G[k][c][b] for k in range(n)))
    if MUTATE:   # plant: contraction on the first and fourth slots
        Ric = sympy.Matrix(n, n, lambda b, d: sum(Rup[(a, b, d, a)] for a in range(n)))
    else:
        Ric = sympy.Matrix(n, n, lambda b, d: sum(Rup[(a, b, a, d)] for a in range(n)))
    Rs = sum(gi[b, d] * Ric[b, d] for b in range(n) for d in range(n))
    Ein = sympy.Matrix(n, n, lambda b, d: Ric[b, d] - g[b, d] * Rs / 2)
    Rlow = {(a, b, c, d): sum(g[a, k] * Rup[(k, b, c, d)] for k in range(n))
            for a in range(n) for b in range(n) for c in range(n) for d in range(n)}
    Ricw = sympy.Matrix(n, n, lambda b, d: sum(Rup[(a, b, a, d)] for a in range(n)))   # Weyl uses the true Ricci
    Rsw = sum(gi[b, d] * Ricw[b, d] for b in range(n) for d in range(n))
    C = {}
    for (a, b, c, d), val in Rlow.items():
        C[(a, b, c, d)] = (val - (g[a, c] * Ricw[b, d] - g[a, d] * Ricw[b, c] - g[b, c] * Ricw[a, d]
                                  + g[b, d] * Ricw[a, c]) / 2 + Rsw * (g[a, c] * g[b, d] - g[a, d] * g[b, c]) / 6)
    return G, C, Ein


def c4(C, A, B, Cc, D):
    return sum(C[(a, b, c, d)] * A[a] * B[b] * Cc[c] * D[d] for a in range(4) for b in range(4) for c in range(4)
               for d in range(4) if A[a] != 0 and B[b] != 0 and Cc[c] != 0 and D[d] != 0)


def spin(g, G, l, nv, m, mb):
    def nab(V):
        Vl = [sum(g[a, b] * V[b] for b in range(4)) for a in range(4)]
        return [[diff(Vl[a], X[b]) - sum(G[c][a][b] * Vl[c] for c in range(4)) for b in range(4)] for a in range(4)]

    def bil(N, A, B):
        return sum(N[a][b] * A[a] * B[b] for a in range(4) for b in range(4))
    Nl, Nn, Nm = nab(l), nab(nv), nab(m)
    sc = {'kap': bil(Nl, m, l), 'sig': bil(Nl, m, m), 'rho': bil(Nl, m, mb), 'tau': bil(Nl, m, nv),
          'nu': -bil(Nn, mb, nv), 'lam': -bil(Nn, mb, mb), 'mu': -bil(Nn, mb, m), 'pi': -bil(Nn, mb, l),
          'eps': (bil(Nl, nv, l) - bil(Nm, mb, l)) / 2, 'gam': (bil(Nl, nv, nv) - bil(Nm, mb, nv)) / 2,
          'bet': (bil(Nl, nv, m) - bil(Nm, mb, m)) / 2, 'alp': (bil(Nl, nv, mb) - bil(Nm, mb, mb)) / 2}
    return {k: simplify(v) for k, v in sc.items()}


def conjv(V):
    return [sympy.conjugate(x) for x in V]


def dd(V, F):
    return sum(V[i] * diff(F, X[i]) for i in range(4))


# ------------------------------------------------------------------ background and Weyl sign
gB = metric(M, S.Zero)
GB, CB, EB = geometry(gB)
lK = [S.Zero, S.One, S.Zero, S.Zero]
nK = [S.One, -(1 - 2 * M / r) / 2, S.Zero, S.Zero]
m0 = [S.Zero, S.Zero, 1 / (sqrt(2) * r), I / (sqrt(2) * r * sin(th))]
mb0 = conjv(m0)
s_w = simplify((-M / r**3) / c4(CB, lK, m0, mb0, nK))   # paper: Psi_2 = -M/r^3 fixes the Weyl sign
assert s_w in (S.One, -S.One)
scB = spin(gB, GB, lK, nK, m0, mb0)
Psi2B = simplify(s_w * c4(CB, lK, m0, mb0, nK))


def T_op(sc, Psi2, h, l, nv, m, mb):
    """paper: d_4 F_4 - d_3 F_3 - 3 Psi_2 acting on h."""
    cj = {k: sympy.conjugate(v) for k, v in sc.items()}
    F4 = dd(l, h) + (4 * sc['eps'] - sc['rho']) * h
    F3 = dd(m, h) + (4 * sc['bet'] - sc['tau']) * h
    d4 = dd(nv, F4) + (3 * sc['gam'] - cj['gam'] + 4 * sc['mu'] + cj['mu']) * F4
    d3 = dd(mb, F3) + (-cj['tau'] + cj['bet'] + 3 * sc['alp'] + 4 * sc['pi']) * F3
    return d4 - d3 - 3 * Psi2 * h


def S_G(sc, Gnn, Gnmb, Gmbmb, nv, mb):
    """Definition used: (1/2) x Teukolsky's source structure for the lower extreme with T_ab -> G_ab."""
    cj = {k: sympy.conjugate(v) for k, v in sc.items()}
    a1 = dd(mb, Gnmb) + (-2 * cj['tau'] + 2 * sc['alp']) * Gnmb
    a2 = dd(nv, Gmbmb) + (sc['gam'] - cj['gam'] + cj['mu']) * Gmbmb
    A = a1 - a2
    termA = dd(nv, A) + (3 * sc['gam'] - cj['gam'] + 4 * sc['mu'] + cj['mu']) * A
    b1 = dd(nv, Gnmb) + (2 * sc['gam'] + 2 * cj['mu']) * Gnmb
    b2 = dd(mb, Gnn) + (-cj['tau'] + 2 * cj['bet'] + 2 * sc['alp']) * Gnn
    B = b1 - b2
    termB = dd(mb, B) + (-cj['tau'] + cj['bet'] + 3 * sc['alp'] + 4 * sc['pi']) * B
    return (termA + termB) / 2


def proj(Ein, A, B):
    return sum(Ein[a, b] * A[a] * B[b] for a in range(4) for b in range(4))


def perturbed_tetrad(g, f):
    """paper: l = d_r, n = d_u - (1/2) g_uu d_r, m = e^f m_0 (g_uu of the full metric, signature +---)."""
    l = [S.Zero, S.One, S.Zero, S.Zero]
    nv = [S.One, -g[0, 0] / 2, S.Zero, S.Zero]
    m = [exp(f) * x for x in m0]
    return l, nv, m, conjv(m)


def first(ex, p):
    return diff(ex, p).subs(p, 0)


# ------------------------------------------------------------------ normalization of S_G on a non-vacuum perturbation
Wf, Zf, Kf = Function('W', real=True), Function('Z', real=True), Function('K', real=True)
fc = eps * Wf(u) * Zf(th)
Af = Function('A', real=True)
an = eps * Af(u, r, th)
gC = metric(M, fc, extra_uu=eps * Kf(u, th) / r, aniso=an)
GC, CC, EC = geometry(gC)
lC, nC, _, _ = perturbed_tetrad(gC, fc)
mC = [S.Zero, S.Zero, (1 + fc - an / 2) / (sqrt(2) * r), I * (1 + fc + an / 2) / (sqrt(2) * r * sin(th))]
mbC = conjv(mC)
calib_tetrad_null = all(simplify(first(sum(gC[a, b] * A_[a] * B_[b] for a in range(4) for b in range(4)), eps)) == 0
                        for A_, B_ in [(mC, mbC), (mC, mC), (nC, nC), (lC, nC), (nC, mC), (lC, mC)])
Psi4C = first(s_w * c4(CC, nC, mbC, nC, mbC), eps)
EinC1 = EC.applyfunc(lambda x: first(x, eps))
slotsC = [proj(EinC1, nK, nK), proj(EinC1, nK, mb0), proj(EinC1, mb0, mb0)]
calib = simplify(expand(T_op(scB, Psi2B, Psi4C, lK, nK, m0, mb0) - S_G(scB, *slotsC, nK, mb0)))
calib_slots_nonzero = [simplify(x) != 0 for x in slotsC]

# ------------------------------------------------------------------ the mass x wave row
varpi = exp(-2 * u / M)                    # paper: "\varpi(u)=e^{-2u/M}", M the background mass: held fixed
Y = (3 * cos(th)**2 - 1) / 2               # paper: "Y=P_2(x)", x = cos(theta)
f = eps * varpi * Y
g = metric(M + dM, f)                      # background mass M + deltaM, wave profile held fixed
Gm, Cm, Em = geometry(g)
l, nv, m, mb = perturbed_tetrad(g, f)
# first-order rotation about l (wave direction) so that Psi_3 = 0 at first order: c = -Psi_3^[1]/(3 Psi_2)
Psi3_1 = simplify(first(s_w * c4(Cm, l, nv, mb, nv), eps).subs(dM, 0))
crot = simplify(-Psi3_1 / (3 * Psi2B)) * eps
cb = sympy.conjugate(crot)
nv_r = [nv[i] + cb * m[i] + crot * mb[i] + crot * cb * l[i] for i in range(4)]
m_r = [m[i] + crot * l[i] for i in range(4)]
mb_r = conjv(m_r)
Psi4 = s_w * c4(Cm, nv_r, mb_r, nv_r, mb_r)
Psi1 = s_w * c4(Cm, l, nv_r, l, m_r)
Psi3 = s_w * c4(Cm, l, nv_r, mb_r, nv_r)
transverse_first_order = simplify(first(Psi1, eps).subs(dM, 0)) == 0 and simplify(first(Psi3, eps).subs(dM, 0)) == 0
phi = simplify(first(Psi4, eps).subs(dM, 0))
x = cos(th)
phi_paper = 3 * varpi * (1 - x**2) * (r / M - 1) / r**2     # paper: "\phi=3\varpi(1-x^2)(r/M-1)/r^2"
Q2 = simplify(first(first(Psi4, eps), dM))
# operator of the perturbed tetrad in the mass direction: outgoing Kinnersley tetrad of M + deltaM
Mp = symbols('Mp', positive=True)
gKp = metric(Mp, S.Zero)
GKp, CKp, _ = geometry(gKp)
nKp = [S.One, -(1 - 2 * Mp / r) / 2, S.Zero, S.Zero]
scKp = spin(gKp, GKp, lK, nKp, m0, mb0)
Psi2Kp = simplify(s_w * c4(CKp, lK, m0, mb0, nKp))
S_full = simplify(-diff(T_op(scKp, Psi2Kp, phi, lK, nKp, m0, mb0), Mp).subs(Mp, M))
T0Q2 = simplify(T_op(scB, Psi2B, Q2, lK, nK, m0, mb0))
G1 = Em.applyfunc(lambda z_: simplify(first(z_, eps).subs(dM, 0)))
G2 = Em.applyfunc(lambda z_: simplify(first(first(z_, eps), dM)))
G2_slots = [simplify(proj(G2, nK, nK)), simplify(proj(G2, nK, mb0)), simplify(proj(G2, mb0, mb0))]
minus_SG_G2 = simplify(-S_G(scB, *G2_slots, nK, mb0))
minus_SG_from_relation = simplify(S_full - T0Q2)            # paper: S_full - T_0 Q_2 = -S_G[G_2]

# ------------------------------------------------------------------ comparisons
point = {M: 1, r: 4, th: pi / 3, u: 0}                       # paper: "M=1, r=4, x=1/2, u=0"
vals = [simplify(S_full.subs(point)), simplify(T0Q2.subs(point)), simplify(minus_SG_G2.subs(point))]
# paper: "Mass $\times$ wave&$-27/1024$&$0$&$-27/1024$\\"
printed = [Rational(-27, 1024), S.Zero, Rational(-27, 1024)]
# paper: "(G_2)_{uu}=6\,\delta M \varpi'Y/r^2" (per unit deltaM)
G2uu_paper = 6 * diff(varpi, u) * Y / r**2
# paper: "S_{\rm full}=\frac{3\delta M}{2r^4} \varpi'(\partial_\theta^2-\cot\theta\,\partial_\theta)Y"
S_full_display = Rational(3, 2) / r**4 * diff(varpi, u) * (diff(Y, th, 2) - cot(th) * diff(Y, th))
checks = {
    'Psi2_background_is_minus_M_over_r3': simplify(Psi2B + M / r**3) == 0,
    'first_order_wave_is_vacuum': all(z_ == 0 for z_ in G1),
    'transverse_at_first_order': bool(transverse_first_order),
    'phi_equals_paper': simplify(phi - phi_paper) == 0,
    'S_G_normalization_T0_Psi4_1_equals_S_G_G1': calib == 0,
    'S_G_normalization_uses_all_three_slots': all(calib_slots_nonzero),
    'S_G_normalization_tetrad_null_to_first_order': bool(calib_tetrad_null),
    'S_full_equals_display': simplify(S_full - S_full_display) == 0,
    'relation_S_full_minus_T0Q2_equals_minus_S_G_G2_on_patch': simplify(minus_SG_from_relation - minus_SG_G2) == 0,
    'G2_only_uu_component': all(simplify(G2[a, b]) == 0 for a in range(4) for b in range(4) if (a, b) != (0, 0)),
    'G2_only_nn_slot': G2_slots[1] == 0 and G2_slots[2] == 0,
    'G2_uu_equals_paper': simplify(G2[0, 0] - G2uu_paper) == 0,
}
agree_row = all(simplify(a_ - b_) == 0 for a_, b_ in zip(vals, printed))
ok = agree_row and all(checks.values())
verdict = 'AGREES' if ok else 'DIFFERS'
computed = {'S_full': str(S_full), 'Q2': str(Q2), 'T0Q2': str(T0Q2), 'minus_SG_G2': str(minus_SG_G2),
            'minus_SG_from_printed_relation': str(minus_SG_from_relation), 'G2_uu': str(G2[0, 0]),
            'G2_nn_nmbar_mbarmbar': [str(z_) for z_ in G2_slots], 'phi': str(phi),
            'rotation_c_over_eps': str(simplify(crot / eps)),
            'row_at_M1_r4_x1/2_u0': [str(z_) for z_ in vals], 'weyl_sign_s': str(s_w),
            'checks': {k: bool(v) for k, v in checks.items()}}
paper = {'row': [str(z_) for z_ in printed], 'G2_uu': '6 deltaM varpi\' Y / r^2 = ' + str(G2uu_paper),
         'S_full_display': str(S_full_display)}
inputs = {'metric': 'Schwarzschild(M + deltaM) + epsilon_w h_1 (affine), signature (+---)',
          'profile': 'varpi = exp(-2u/M), Y = P_2(cos theta), M held fixed in the profile',
          'tetrad': 'l = d_r, n = d_u - (1/2) g_uu d_r, m = e^f m_0, rotated about l (first order)',
          'point': 'M = 1, r = 4, x = 1/2, u = 0', 'mutate': MUTATE}
print('inputs:', json.dumps(inputs, sort_keys=True))
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(paper, sort_keys=True))
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
name = 'mass_wave_row_mutated.json' if MUTATE else 'mass_wave_row.json'
with open(os.path.join(here, name), 'w', encoding='utf-8') as fh:
    json.dump({'inputs': inputs, 'computed': computed, 'manuscript': paper, 'verdict': verdict,
               'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
sys.exit(0 if verdict == 'AGREES' else 1)
