"""Spin x wave and wave x wave second-order sources of the lower extreme equation on the Robinson-Trautman wave.

Paper 'The Unrestricted Tidal Sky'. Appendix passage on the Robinson-Trautman quadrupole wave, table rows
  Spin $\\times$ wave&$801i/8192$&$3177i/32768$&$27i/32768$
  Wave $\\times$ wave&$-333/4096$&$1197/4096$&$-765/2048$
with columns S_full, T_0 Q_2, -S_G[G_2] at M = 1, r = 4, x = 1/2, u = 0, related by S_full - T_0 Q_2 = -S_G[G_2].

Definitions used (the paper's wording governs where it states them):
 metric: signature (+---) = negative of the displayed components; Schwarzschild in outgoing coordinates
   (u, r, x = cos theta, phi) plus, on the affine lift, eps * (first-order Robinson-Trautman coefficient, f = varpi Y,
   Y = P_2(x), varpi = e^{-2u/M}) and a * (slow-Kerr tangent g'_{u phi} = -2M(1-x^2)/r, g'_{r phi} = 1-x^2 in the
   displayed signature); no second-order metric coefficient.
 lower operator: d4 F4 - d3 F3 - 3 Psi2 with F3 = delta + 4 beta - tau, F4 = D + 4 epsilon - rho,
   d3 = deltabar - taubar + betabar + 3 alpha + 4 pi, d4 = Delta + 3 gamma - gammabar + 4 mu + mubar.
 background tetrad: outgoing Kinnersley l = d_r, n = d_u - (F/2) d_r, m = (d_theta + i/sin(theta) d_phi)/(sqrt(2) r).
 perturbed tetrad (printed in the paper, appendix "Exact curvature-wave equations and their differential
   content", subsection "Explicit higher-order source calculations"): spin direction = the outgoing Kinnersley tetrad of Kerr to first order in a;
   wave direction = l = d_r, n = d_u - (g_uu/2) d_r, m = e^f m_0, rotated about l by c = -Psi3^(1)/(3 Psi2) so that
   Psi1 = Psi3 = 0 at first order; mixed/second-order terms by the symmetric null-normalisation correction.
 Psi_k signs: Psi2 = -C(l,m,mbar,n), Psi4 = -C(n,mbar,n,mbar), Riemann R^a_{bcd} = d_c Gamma^a_{db} - ...,
   so that Psi2 = -M/r^3 on the background.
 Q_2: coefficient of a*eps (spin x wave, per unit variation) or of eps^2 (wave x wave) of Psi4.
 S_full: minus the same coefficient of the full operator applied to the first-order Psi4.
 S_G: 1/2 x Teukolsky's source structure acting on the Einstein tensor G_ab = R_ab - g_ab R/2 with background
   coefficients, d4[(deltabar - 2 taubar + 2 alpha) G_n mbar - (Delta + 2 gamma - 2 gammabar + mubar) G_mbar mbar]
   + d3[(Delta + 2 gamma + 2 mubar) G_n mbar - (deltabar - taubar + 2 betabar + 2 alpha) G_nn].
Exact symbolic arithmetic.
"""
import json
import os
import sys

import sympy
from sympy import I, Rational, S, cancel, diff, exp, expand, factorial, simplify, sqrt, symbols

u, r, x, ph = symbols('u r x phi', real=True)
a, e = symbols('a epsilon', real=True)
X = [u, r, x, ph]
M = S.One
F = 1 - 2 * M / r
s = sqrt(1 - x**2)
varpi = exp(-2 * u / M)
Y = (3 * x**2 - 1) / 2
phi = 3 * varpi * (1 - x**2) * (r / M - 1) / r**2      # paper: the signed first-order lower extreme
POINT = {u: 0, r: 4, x: Rational(1, 2)}
CAPS = None                                            # (max power of a, max power of eps)


def cj(z):
    # complex conjugation on the patch: every symbol, sqrt(1-x^2) and exp(.) are real there
    return sympy.sympify(z).xreplace({I: -I})


def sp(z):
    return cancel(expand(z))


def trunc(z):
    """Taylor polynomial in (a, eps) up to CAPS."""
    out = S.Zero
    for i in range(CAPS[0] + 1):
        for j in range(CAPS[1] + 1):
            c = z
            if i:
                c = diff(c, a, i)
            if j:
                c = diff(c, e, j)
            c = sp(c.subs({a: 0, e: 0}))
            if c != 0:
                out += c * a**i * e**j / (factorial(i) * factorial(j))
    return out


def coeff(z, i, j):
    c = z
    if i:
        c = diff(c, a, i)
    if j:
        c = diff(c, e, j)
    return sp(c.subs({a: 0, e: 0}) / (factorial(i) * factorial(j)))


def metric(spin):
    f1 = varpi * Y
    g = sympy.zeros(4, 4)
    g[0, 0] = F + e * ((2 * f1 - 6 * f1) - 2 * r * diff(f1, u))   # Delta_Omega Y = -6 Y
    g[0, 1] = g[1, 0] = S.One
    g[2, 2] = -r**2 * (1 - 2 * e * f1) / (1 - x**2)
    g[3, 3] = -r**2 * (1 - 2 * e * f1) * (1 - x**2)
    if spin:
        g[0, 3] = g[3, 0] = a * 2 * M * (1 - x**2) / r
        g[1, 3] = g[3, 1] = -a * (1 - x**2)
    return g


class Geometry:
    def __init__(self, g):
        self.g = g
        g0 = g.subs({a: 0, e: 0})
        g0i = g0.inv().applyfunc(sp)
        H = (g - g0).applyfunc(sp)
        gi, term = g0i, g0i
        for _ in range(sum(CAPS)):
            term = (-term * H * g0i).applyfunc(trunc)
            gi = gi + term
        self.gi = gi.applyfunc(trunc)
        self.Gam = [[[trunc(sum(self.gi[A, D] * (diff(g[D, B], X[C]) + diff(g[D, C], X[B]) - diff(g[B, C], X[D]))
                                for D in range(4)) / 2) for C in range(4)] for B in range(4)] for A in range(4)]
        self._R = {}

    def dot(self, P, Q):
        return trunc(sum(self.g[A, B] * P[A] * Q[B] for A in range(4) for B in range(4)))

    def nabla_low(self, V):
        Vl = [trunc(sum(self.g[A, B] * V[B] for B in range(4))) for A in range(4)]
        return [[trunc(diff(Vl[A], X[B]) - sum(self.Gam[C][A][B] * Vl[C] for C in range(4))) for B in range(4)]
                for A in range(4)]

    def Rup(self, A, B, C, D):
        key = (A, B, C, D)
        if key not in self._R:
            self._R[key] = trunc(diff(self.Gam[A][D][B], X[C]) - diff(self.Gam[A][C][B], X[D])
                                 + sum(self.Gam[A][C][E] * self.Gam[E][D][B] - self.Gam[A][D][E] * self.Gam[E][C][B]
                                       for E in range(4)))
        return self._R[key]

    def R(self, A, B, C, D):
        return sum(self.g[A, E] * self.Rup(E, B, C, D) for E in range(4) if self.g[A, E] != 0)

    def contract(self, P, Q, R_, T_):
        tot = S.Zero
        for A in range(4):
            for B in range(4):
                for C in range(4):
                    for D in range(4):
                        if A == B or C == D:
                            continue
                        c = P[A] * Q[B] * R_[C] * T_[D]
                        if c != 0:
                            tot += c * self.R(A, B, C, D)
        return trunc(tot)

    def einstein(self):
        Ric = [[trunc(sum(self.Rup(A, B, A, D) for A in range(4))) for D in range(4)] for B in range(4)]
        Rs = trunc(sum(self.gi[A, B] * Ric[A][B] for A in range(4) for B in range(4)))
        return [[trunc(Ric[A][B] - self.g[A, B] * Rs / 2) for B in range(4)] for A in range(4)]


def normalise(geo, l, n, m):
    """Symmetric correction e_i -> e_i - 1/2 dN_ij eta^jk e_k (dN = Gram - eta), iterated."""
    for _ in range(sum(CAPS)):
        mb = [cj(c) for c in m]
        d = geo.dot
        dll, dnn, dmm, dln = d(l, l), d(n, n), d(m, m), d(l, n) - 1
        dlm, dnm, dmmb = d(l, m), d(n, m), d(m, mb) + 1
        h = Rational(1, 2)
        l2 = [trunc(l[i] - h * (dll * n[i] + dln * l[i]) + h * (dlm * mb[i] + cj(dlm) * m[i])) for i in range(4)]
        n2 = [trunc(n[i] - h * (dln * n[i] + dnn * l[i]) + h * (dnm * mb[i] + cj(dnm) * m[i])) for i in range(4)]
        m2 = [trunc(m[i] - h * (dlm * n[i] + dnm * l[i]) + h * (dmm * mb[i] + dmmb * m[i])) for i in range(4)]
        l, n, m = l2, n2, m2
    return l, n, m


def is_null(geo, l, n, m):
    mb = [cj(c) for c in m]
    return all(sp(q) == 0 for q in [geo.dot(l, l), geo.dot(n, n), geo.dot(m, m), geo.dot(l, n) - 1,
                                     geo.dot(l, m), geo.dot(n, m), geo.dot(m, mb) + 1])


def con(N, P, Q):
    return trunc(sum(P[A] * Q[B] * N[A][B] for A in range(4) for B in range(4)))


def spin_coefficients(geo, l, n, m):
    mb = [cj(c) for c in m]
    Nl, Nn, Nm = geo.nabla_low(l), geo.nabla_low(n), geo.nabla_low(m)
    h = Rational(1, 2)
    return dict(rho=con(Nl, m, mb), tau=con(Nl, m, n), mu=-con(Nn, mb, m), pi=-con(Nn, mb, l),
                eps=trunc(h * (con(Nl, n, l) - con(Nm, mb, l))), gam=trunc(h * (con(Nl, n, n) - con(Nm, mb, n))),
                alp=trunc(h * (con(Nl, n, mb) - con(Nm, mb, mb))), bet=trunc(h * (con(Nl, n, m) - con(Nm, mb, m))))


def dd(V, f):
    return sum(V[A] * diff(f, X[A]) for A in range(4))


def lower_operator(sc, l, n, m, Psi2, f):
    mb = [cj(c) for c in m]
    F4f = dd(l, f) + (4 * sc['eps'] - sc['rho']) * f
    F3f = dd(m, f) + (4 * sc['bet'] - sc['tau']) * f
    d4 = dd(n, F4f) + (3 * sc['gam'] - cj(sc['gam']) + 4 * sc['mu'] + cj(sc['mu'])) * F4f
    d3 = dd(mb, F3f) + (-cj(sc['tau']) + cj(sc['bet']) + 3 * sc['alp'] + 4 * sc['pi']) * F3f
    return trunc(d4 - d3 - 3 * Psi2 * f)


# background quantities
l0 = [S.Zero, S.One, S.Zero, S.Zero]
n0 = [S.One, -F / 2, S.Zero, S.Zero]
m0 = [S.Zero, S.Zero, -s / (sqrt(2) * r), I / (s * sqrt(2) * r)]
mb0 = [cj(c) for c in m0]
CAPS = (0, 0)
geo0 = Geometry(metric(False).subs(e, 0))
SC0 = spin_coefficients(geo0, l0, n0, m0)


def T0(f):
    return sp(lower_operator(SC0, l0, n0, m0, -M / r**3, f))


def S_G(G):
    def proj(P, Q):
        return sp(sum(G[A][B] * P[A] * Q[B] for A in range(4) for B in range(4)))
    Gnn, Gnm, Gmm = proj(n0, n0), proj(n0, mb0), proj(mb0, mb0)
    sc = SC0
    Aq = dd(mb0, Gnm) + (-2 * cj(sc['tau']) + 2 * sc['alp']) * Gnm \
        - (dd(n0, Gmm) + (2 * sc['gam'] - 2 * cj(sc['gam']) + cj(sc['mu'])) * Gmm)
    Bq = dd(n0, Gnm) + (2 * sc['gam'] + 2 * cj(sc['mu'])) * Gnm \
        - (dd(mb0, Gnn) + (-cj(sc['tau']) + 2 * cj(sc['bet']) + 2 * sc['alp']) * Gnn)
    d4A = dd(n0, Aq) + (3 * sc['gam'] - cj(sc['gam']) + 4 * sc['mu'] + cj(sc['mu'])) * Aq
    d3B = dd(mb0, Bq) + (-cj(sc['tau']) + cj(sc['bet']) + 3 * sc['alp'] + 4 * sc['pi']) * Bq
    return sp((d4A + d3B) / 2)


def row(spin):
    global CAPS
    CAPS = (1, 1) if spin else (0, 2)
    top = (1, 1) if spin else (0, 2)
    geo = Geometry(metric(spin))
    f1 = varpi * Y
    l = list(l0)
    n = [n0[0], n0[1] - e * coeff(geo.g[0, 0], 0, 1) / 2, S.Zero, S.Zero]
    m = [m0[A] * (1 + e * f1) for A in range(4)]
    if spin:   # outgoing Kinnersley tetrad of Kerr to first order in a
        n[3] = n[3] + a / r**2
        m[0] = m[0] + a * I * s / (sqrt(2) * r)
        m[2] = m[2] * (1 - a * I * x / r)
        m[3] = m[3] * (1 - a * I * x / r)
    l, n, m = normalise(geo, l, n, m)
    mb = [cj(c) for c in m]
    psi3_1 = coeff(-geo.contract(l, n, mb, n), 0, 1)
    c = sp(-psi3_1 / (3 * (-M / r**3)))              # rotation about l making Psi3 = 0 at first order
    n = [trunc(n[A] + e * cj(c) * m0[A] + e * c * mb0[A]) for A in range(4)]
    m = [trunc(m[A] + e * c * l0[A]) for A in range(4)]
    l, n, m = normalise(geo, l, n, m)
    mb = [cj(q) for q in m]
    checks = {'tetrad null to the order kept': is_null(geo, l, n, m),
              'Psi1 = Psi3 = 0 at first order': all(
                  coeff(geo.contract(l, n, mb, n), *k) == 0 and coeff(geo.contract(l, n, l, m), *k) == 0
                  for k in ([(1, 0), (0, 1)] if spin else [(0, 1)]))}
    Psi4 = -geo.contract(n, mb, n, mb)
    Psi2 = -geo.contract(l, m, mb, n)
    checks['first-order Psi4 is the stated phi'] = sp(coeff(Psi4, 0, 1) - phi) == 0
    checks['Psi2 = -M/r^3 on the background'] = sp(coeff(Psi2, 0, 0) + M / r**3) == 0
    Q2 = coeff(Psi4, *top)
    sc = spin_coefficients(geo, l, n, m)
    first = trunc(sum(coeff(Psi4, *k) * a**k[0] * e**k[1] for k in [(1, 0), (0, 1)]))
    S_full = sp(-coeff(lower_operator(sc, l, n, m, Psi2, first), *top))
    Gab = geo.einstein()
    checks['first-order Einstein tensor vanishes'] = all(coeff(Gab[A][B], *k) == 0 for A in range(4)
                                                         for B in range(4) for k in [(1, 0), (0, 1)])
    G2 = [[coeff(Gab[A][B], *top) for B in range(4)] for A in range(4)]
    T0Q2 = T0(Q2)
    mSG = sp(-S_G(G2))
    checks['S_full - T0 Q2 = -S_G[G2] on the patch'] = sp(S_full - T0Q2 - mSG) == 0
    vals = [simplify(sympy.radsimp(expand(simplify(q.subs(POINT))))) for q in (S_full, T0Q2, mSG)]
    tetrad = {'l': [str(q) for q in l], 'n': [str(q) for q in n], 'm': [str(q) for q in m],
              'wave rotation c (n += eps(cbar m + c mbar), m += eps c l)': str(c)}
    return vals, checks, tetrad, {'S_full': str(S_full), 'T0Q2': str(T0Q2), '-S_G[G2]': str(mSG), 'Q2': str(Q2)}


printed = {'spin x wave': [801 * I / 8192, 3177 * I / 32768, 27 * I / 32768],
           'wave x wave': [Rational(-333, 4096), Rational(1197, 4096), Rational(-765, 2048)]}
names = ['S_full', 'T0 Q2', '-S_G[G2]']
report = {'inputs': {'M': 1, 'table point': 'r = 4, x = 1/2, u = 0', 'profile': 'varpi = exp(-2u/M)', 'Y': 'P_2(x)',
                     'phi': str(phi)}}
allok = True
for label, spin in [('spin x wave', True), ('wave x wave', False)]:
    vals, checks, tetrad, fns = row(spin)
    per = {}
    for k in range(3):
        ok = simplify(vals[k] - printed[label][k]) == 0
        allok = allok and ok
        per[names[k]] = {'computed': str(vals[k]), 'manuscript': str(printed[label][k]),
                         'verdict': 'AGREES' if ok else 'DIFFERS'}
    allok = allok and all(checks.values())
    report[label] = {'values': per, 'checks': checks, 'tetrad used': tetrad, 'functions on the patch': fns}
    print(label)
    print('  tetrad used:', json.dumps(tetrad))
    for k in range(3):
        print('  %-9s computed %-14s manuscript %-14s %s' % (names[k], per[names[k]]['computed'],
                                                            per[names[k]]['manuscript'], per[names[k]]['verdict']))
    for kk, vv in checks.items():
        print('  check:', kk, vv)
verdict = 'AGREES' if allok else 'DIFFERS'
report['verdict'] = verdict
report['python'] = sys.version
report['sympy'] = sympy.__version__
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'wave_sources_spin_and_wave.json'), 'w', encoding='utf-8') as fh:
    json.dump(report, fh, indent=1, sort_keys=True)
    fh.write('\n')
sys.exit(0 if verdict == 'AGREES' else 1)
