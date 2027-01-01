"""First variation of the opposite-axis shear-derivative combination on a jet family through open Kerr.

Paper 'The Unrestricted Tidal Sky'. Passage after the display of the first-variation formula: "A real-analytic
vacuum family through open Kerr with a=3/5, M=13/20, for which this first-order combination is nonzero, exists. It
is obtained by a Cauchy--Kowalevski realization of its jet data at one event, is given there only by those jet data
and has no closed form. At that event, in the axis frame, the first variation of the combination (the bracket on
the right) is 23280512/15234375 - (6537632/3046875) i."

What the script does (exact arithmetic in Q(i); truncated Taylor jets in four coordinates x0..x3 and a family
parameter tau; no floating point, no tolerance):
  1. Kerr in Plebanski-Carter form (signature +,-,-,-), a = 3/5 (k = a^2 = 9/25), M = 13/20, at the event
     p = (tc, sg, pp, r) = (0, 0, 12/25, 144/125), with the explicit null tetrad l, n, m of the principal frame.
  2. The trial metric g(tau) = (Taylor jet of Kerr to x-degree 4) + tau h, where h is the homogeneous quartic
     built from two null-wave curvature elements (definitions below, "definition used").  h = O(|x|^4), so the metric
     3-jet at p is Kerr's for every tau; the script prints this and the vacuum condition (Ricci jet through x-degree 2
     vanishes for every tau; exactly linear in tau there).  By the Cauchy--Kowalevski step the jet is the 4-jet at p
     of a real-analytic vacuum family; only the jet enters the value.
  3. The tetrad of the family: Gram renormalisation, then null rotations about l and about n until Psi1 = Psi3 = 0
     through x-degree 2 (modulo tau^3).
  4. The combination
        Cmb = (Delta - 3 gamma + gammabar + mu - mubar) sigma + (D + 3 epsbar - eps + rho - rhobar) lambdabar
     of the family's own tetrad, and dCmb = coefficient of tau^1 of Cmb at p.  Because sigma and lambda vanish on the
     background, this is the bracket [(Delta-3gamma+gammabar+mu-mubar)_0 sigmadot + (D+3epsbar-eps+rho-rhobar)_0
     lambdadotbar] of the display.  Route 1: direct.  Route 2: background operators applied to the tau-coefficients
     sigmadot, lambdadot.  Route 3: d/dtau of (eth S - S T), eth S = delta S - (beta - alphabar) S, S = tau + pibar,
     T = tau - pibar.
  5. Exact comparison with 23280512/15234375 - 6537632 i/3046875: prints AGREES or DIFFERS.
  6. Control: the exact Kerr-parameter family k -> 9/25 + tau/8 (same code path) gives dCmb = 0.

Conventions used (definitions used): Weyl scalars Psi0 = -C(l,m,l,m), Psi1 = -C(l,n,l,m), Psi2 = -C(l,m,mbar,n),
Psi3 = -C(l,n,mbar,n), Psi4 = -C(n,mbar,n,mbar); spin coefficients kappa = m^a D l_a, sigma = m^a delta l_a,
rho = m^a deltabar l_a, tau = m^a Delta l_a, nu = -mbar^a Delta n_a, lambda = -mbar^a deltabar n_a,
mu = -mbar^a delta n_a, pi = -mbar^a D n_a, eps = (n^a D l_a - mbar^a D m_a)/2, beta = (n^a delta l_a - mbar^a delta m_a)/2,
alpha = (n^a deltabar l_a - mbar^a deltabar m_a)/2, gamma = (n^a Delta l_a - mbar^a Delta m_a)/2, where
D = l^a d_a, Delta = n^a d_a, delta = m^a d_a, deltabar = mbar^a d_a; Riemann R^a_{bcd} = d_c Gamma^a_{db} - d_d Gamma^a_{cb}
+ Gamma^a_{ce} Gamma^e_{db} - Gamma^a_{de} Gamma^e_{cb}; Ricci R_{bd} = g^{ac} R_{abcd}; tetrad products
l.n = 1, m.mbar = -1 (signature +,-,-,-).

usage: python3 first_variation_witness.py [--mutate]
  --mutate  adds 1 to one coefficient of the perturbation jet (a must-fail control: the output must be DIFFERS).
"""
import itertools
import json
import os
import platform
import sys
import time

import sympy as sp
from sympy import QQ_I
from sympy.polys.rings import ring

ZERO4 = (0, 0, 0, 0)
PRINTED = sp.Rational(23280512, 15234375) - sp.I * sp.Rational(6537632, 3046875)


# ----------------------------------------------------------------------------------------------------------
# exact truncated jets over Q(i): x-degree <= K, family-parameter degree <= TT
# ----------------------------------------------------------------------------------------------------------
class JetCtx:
    def __init__(self, base, K, TT=1):
        self.K, self.TT = K, TT
        self.base = [sp.Rational(b) for b in base]
        self.R, *gens = ring('x0,x1,x2,x3,t', QQ_I)
        self.x, self.t = gens[:4], gens[4]
        self.zero, self.one = self.R(0), self.R(1)
        self.nil = K + TT + 1

    def trunc(self, p):
        K, TT = self.K, self.TT
        return self.R({m: c for m, c in p.terms() if sum(m[:4]) <= K and m[4] <= TT})

    def mul(self, a, b):
        return self.trunc(a * b)

    def mulk(self, a, b, k):
        return self.R({m: c for m, c in (a * b).terms() if sum(m[:4]) <= k and m[4] <= self.TT})

    def c(self, v):
        v = sp.expand(sp.sympify(v))
        re, im = sp.re(v), sp.im(v)
        assert re.is_Rational and im.is_Rational, 'non Gaussian-rational constant %s' % v
        return self.R(QQ_I(sp.Rational(re), sp.Rational(im)))

    @staticmethod
    def num(c):
        return sp.Rational(c.x) + sp.I * sp.Rational(c.y)

    def val(self, p):
        c0 = dict(p.terms()).get((0, 0, 0, 0, 0), QQ_I(0, 0))
        return self.num(c0)

    def coef(self, p, xm, k=0):
        c0 = dict(p.terms()).get(tuple(xm) + (k,), QQ_I(0, 0))
        return self.num(c0)

    def tcoef(self, p, k):
        return self.R({m[:4] + (0,): c for m, c in p.terms() if m[4] == k})

    def inv(self, a):
        a0 = self.val(a)
        if a0 == 0:
            raise ZeroDivisionError('divisor vanishes at the event')
        ia0 = self.c(1 / a0)
        u = self.mul(a, ia0) - self.one
        out, term = self.one, self.one
        for _ in range(self.nil):
            term = self.mul(term, -u)
            out = out + term
        return self.trunc(self.mul(out, ia0))

    def powq(self, a, alpha):
        alpha = sp.Rational(alpha)
        assert self.val(a) == 1
        u = a - self.one
        out, term = self.one, self.one
        for k in range(1, self.nil + 1):
            term = self.mul(term, u)
            out = out + self.c(sp.binomial(alpha, k)) * term
        return self.trunc(out)

    def conj(self, p):
        return self.R({m: QQ_I(c.x, -c.y) for m, c in p.terms()})

    def d(self, p, i):
        return p.diff(self.x[i])

    def maxdeg_nonzero(self, p, maxdeg):
        return [(m, self.num(c)) for m, c in p.terms() if sum(m[:4]) <= maxdeg and c != 0]

    def from_expr(self, e, syms, par=None):
        e = sp.sympify(e)
        cache = {}

        def rec(e):
            if e in cache:
                return cache[e]
            if e.is_Number or e == sp.I:
                r = self.c(e)
            elif e.is_Symbol:
                if par is not None and e == par:
                    r = self.t
                else:
                    i = syms.index(e)
                    r = self.c(self.base[i]) + self.x[i]
            elif e.is_Add:
                r = self.zero
                for a in e.args:
                    r = r + rec(a)
            elif e.is_Mul:
                r = self.one
                for a in e.args:
                    r = self.mul(r, rec(a))
            elif e.is_Pow:
                b, ex = e.args
                ex = sp.Rational(ex)
                bj = rec(b)
                if ex.is_Integer:
                    if ex >= 0:
                        r = self.one
                        for _ in range(int(ex)):
                            r = self.mul(r, bj)
                    else:
                        ib = self.inv(bj)
                        r = self.one
                        for _ in range(int(-ex)):
                            r = self.mul(r, ib)
                else:
                    b0 = self.val(bj)
                    pw = sp.nsimplify(b0 ** ex)
                    assert pw.is_Rational or (sp.re(pw).is_Rational and sp.im(pw).is_Rational), 'irrational power'
                    r = self.mul(self.c(pw), self.powq(self.mul(bj, self.c(1 / b0)), ex))
            else:
                raise ValueError('unsupported expression node %s' % e.func)
            cache[e] = r
            return r
        return self.trunc(rec(e))


class Geometry:
    """metric jets g_ab (+,-,-,-), inverse, Christoffels, Riemann, Ricci, Weyl"""

    def __init__(self, J, g):
        self.J, n = J, 4
        self.g = g
        g0 = sp.Matrix(n, n, lambda a, b: J.val(g[a][b]))
        g0i = g0.inv()
        Y = [[J.c(g0i[a, b]) for b in range(n)] for a in range(n)]
        it = 0
        while (1 << it) <= J.nil:
            GY = [[sum((J.mul(g[a][c], Y[c][b]) for c in range(n)), J.zero) for b in range(n)] for a in range(n)]
            T = [[(2 * J.one if a == b else J.zero) - GY[a][b] for b in range(n)] for a in range(n)]
            Y = [[sum((J.mul(Y[a][c], T[c][b]) for c in range(n)), J.zero) for b in range(n)] for a in range(n)]
            it += 1
        self.gi = Y
        dg = [[[J.d(g[a][b], c) for b in range(n)] for a in range(n)] for c in range(n)]
        half = J.c(sp.Rational(1, 2))
        Gl = [[[J.mul(half, dg[b][d][c] + dg[c][d][b] - dg[d][b][c]) for c in range(n)] for b in range(n)] for d in range(n)]
        k1 = J.K - 1
        self.Gam = [[[sum((J.mulk(Y[a][d], Gl[d][b][c], k1) for d in range(n)), J.zero) for c in range(n)] for b in range(n)] for a in range(n)]
        self._R = None
        self._C = None

    def riemann(self):
        if self._R is not None:
            return self._R
        J, G, n = self.J, self.Gam, 4
        k2 = J.K - 2
        Rup = {}
        for a in range(n):
            for b in range(n):
                for c in range(n):
                    for d in range(c + 1, n):
                        v = J.d(G[a][d][b], c) - J.d(G[a][c][b], d)
                        for e in range(n):
                            v = v + J.mulk(G[a][c][e], G[e][d][b], k2) - J.mulk(G[a][d][e], G[e][c][b], k2)
                        Rup[(a, b, c, d)] = v
        R = {}
        for a in range(n):
            for b in range(n):
                for c in range(n):
                    for d in range(c + 1, n):
                        v = sum((J.mulk(self.g[a][e], Rup[(e, b, c, d)], k2) for e in range(n)), J.zero)
                        R[(a, b, c, d)] = v
                        R[(a, b, d, c)] = -v
                    R[(a, b, c, c)] = J.zero
        self._R = R
        return R

    def ricci(self):
        J, R = self.J, self.riemann()
        k2 = J.K - 2
        return [[sum((J.mulk(self.gi[a][c], R[(a, b, c, d)], k2) for a in range(4) for c in range(4)), J.zero) for d in range(4)] for b in range(4)]

    def weyl(self):
        if self._C is not None:
            return self._C
        J, R, g = self.J, self.riemann(), self.g
        Ric = self.ricci()
        k2 = J.K - 2
        mk_ = lambda a, b: J.mulk(a, b, k2)
        Rs = sum((mk_(self.gi[b][d], Ric[b][d]) for b in range(4) for d in range(4)), J.zero)
        h, s6 = J.c(sp.Rational(1, 2)), J.c(sp.Rational(1, 6))
        C = {}
        for (a, b, c, d), v in R.items():
            w = v - mk_(h, mk_(g[a][c], Ric[b][d]) - mk_(g[a][d], Ric[b][c]) - mk_(g[b][c], Ric[a][d]) + mk_(g[b][d], Ric[a][c]))
            w = w + mk_(s6, mk_(Rs, mk_(g[a][c], g[b][d]) - mk_(g[a][d], g[b][c])))
            C[(a, b, c, d)] = w
        self.Ric = Ric
        self._C = C
        return C


# ----------------------------------------------------------------------------------------------------------
# tetrad calculus on jets
# ----------------------------------------------------------------------------------------------------------
def tr(J, p, k):
    return J.R({m: c for m, c in p.terms() if sum(m[:4]) <= k and m[4] <= J.TT})


def mk(J, a, b, k):
    return tr(J, a * b, k)


class Frame:
    def __init__(self, J, l, n, m, deg):
        self.J, self.deg = J, deg
        self.l = [tr(J, c, deg) for c in l]
        self.n = [tr(J, c, deg) for c in n]
        self.m = [tr(J, c, deg) for c in m]
        self.mb = [J.conj(c) for c in self.m]

    def E(self):
        return [self.l, self.n, self.m, self.mb]


def weyl_frame(G, F):
    J, C = G.J, G.weyl()
    k = min(F.deg, J.K - 2)
    E = F.E()
    T = {key: tr(J, v, k) for key, v in C.items() if v != 0}
    for slot in range(4):
        T2 = {}
        for key, v in T.items():
            a = key[slot]
            for i in range(4):
                e = E[i][a]
                if e == 0:
                    continue
                nk = key[:slot] + (i,) + key[slot + 1:]
                T2[nk] = T2.get(nk, J.zero) + mk(J, v, e, k)
        T = {kk: vv for kk, vv in T2.items() if vv != 0}
    return T


def psis(Cf, J):
    z = J.zero
    g = lambda *a: Cf.get(a, z)
    L, N, M, MB = 0, 1, 2, 3
    return dict(Psi0=-g(L, M, L, M), Psi1=-g(L, N, L, M), Psi2=-g(L, M, MB, N), Psi3=-g(L, N, MB, N), Psi4=-g(N, MB, N, MB))


def spin_coeffs(G, F):
    J = G.J
    k = min(F.deg - 1, J.K - 3)
    l, n, m, mb = F.l, F.n, F.m, F.mb

    def nab(V):
        N = [[tr(J, J.d(V[a], b), k) + sum((mk(J, G.Gam[a][b][c], V[c], k) for c in range(4)), J.zero) for b in range(4)] for a in range(4)]
        return [[sum((mk(J, G.g[a][c], N[c][b], k) for c in range(4)), J.zero) for b in range(4)] for a in range(4)]

    def con(A, B, L):
        return sum((mk(J, mk(J, A[a], B[b], k), L[a][b], k) for a in range(4) for b in range(4) if A[a] != 0 and B[b] != 0), J.zero)
    Ll, Ln, Lm = nab(l), nab(n), nab(m)
    h = J.c(sp.Rational(1, 2))
    return dict(
        kappa=con(m, l, Ll), sigma=con(m, m, Ll), rho=con(m, mb, Ll), tau=con(m, n, Ll),
        nu=-con(mb, n, Ln), lam=-con(mb, mb, Ln), mu=-con(mb, m, Ln), pi=-con(mb, l, Ln),
        eps=h * (con(n, l, Ll) - con(mb, l, Lm)), beta=h * (con(n, m, Ll) - con(mb, m, Lm)),
        alpha=h * (con(n, mb, Ll) - con(mb, mb, Lm)), gamma=h * (con(n, n, Ll) - con(mb, n, Lm)))


class Ops:
    def __init__(self, J, F):
        self.J, self.F = J, F

    def _d(self, V, f, k):
        J = self.J
        return sum((mk(J, V[a], J.d(f, a), k) for a in range(4) if V[a] != 0), J.zero)

    def D(self, f, k): return self._d(self.F.l, f, k)
    def Dl(self, f, k): return self._d(self.F.n, f, k)
    def dl(self, f, k): return self._d(self.F.m, f, k)
    def dlb(self, f, k): return self._d(self.F.mb, f, k)


ETA = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]]


def gram_defect(G, F):
    J = G.J
    k = F.deg
    E = F.E()
    El = [[sum((mk(J, G.g[a][b], Ei[b], k) for b in range(4)), J.zero) for a in range(4)] for Ei in E]
    Gm = [[sum((mk(J, El[i][a], E[j][a], k) for a in range(4)), J.zero) for j in range(4)] for i in range(4)]
    return [[Gm[i][j] - J.c(ETA[i][j]) for j in range(4)] for i in range(4)]


def normalise(G, F, iters=4):
    J = G.J
    for _ in range(iters):
        Dm = gram_defect(G, F)
        if all(v == 0 for row in Dm for v in row):
            return F
        E = F.E()
        X = [[sum((J.c(ETA[i][kk]) * Dm[kk][j] for kk in range(4)), J.zero) for j in range(4)] for i in range(4)]
        h = J.c(sp.Rational(1, 2))
        newE = []
        for i in range(3):
            newE.append([E[i][a] - h * sum((mk(J, E[jj][a], X[jj][i], F.deg) for jj in range(4)), J.zero) for a in range(4)])
        F = Frame(J, newE[0], newE[1], newE[2], F.deg)
    return F


def solve_lin(J, M, rhs, k):
    n = len(rhs)
    A = [[M[i][j] for j in range(n)] + [rhs[i]] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if J.val(A[r][col]) != 0), None)
        if piv is None:
            raise ZeroDivisionError('singular transverse system')
        A[col], A[piv] = A[piv], A[col]
        ip = tr(J, J.inv(A[col][col]), k)
        A[col] = [mk(J, v, ip, k) for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][j] - mk(J, f, A[col][j], k) for j in range(n + 1)]
    return [A[i][n] for i in range(n)]


def transverse(G, F, iters=6):
    """Newton iteration of null rotations about l (a) and about n (b) until Psi1 = Psi3 = 0 through degree F.deg."""
    J = G.J
    k = F.deg
    z = J.zero
    for it in range(iters):
        Cf = weyl_frame(G, F)
        P = psis(Cf, J)
        if all(c == 0 for c in (P['Psi1'], P['Psi3'])):
            return F, it
        g = lambda *a: Cf.get(a, z)
        L, N, M, MB = 0, 1, 2, 3
        var = {'a': dict(dn=[M], dmb=[L]), 'ab': dict(dn=[MB], dm=[L]), 'b': dict(dl=[MB], dm=[N]), 'bb': dict(dl=[M], dmb=[N])}

        def dpsi1(v):
            s = z
            for i in v.get('dl', []):
                s = s - g(i, N, L, M) - g(L, N, i, M)
            for i in v.get('dn', []):
                s = s - g(L, i, L, M)
            for i in v.get('dm', []):
                s = s - g(L, N, L, i)
            return s

        def dpsi3(v):
            s = z
            for i in v.get('dl', []):
                s = s - g(i, N, MB, N)
            for i in v.get('dn', []):
                s = s - g(L, i, MB, N) - g(L, N, MB, i)
            for i in v.get('dmb', []):
                s = s - g(L, N, i, N)
            return s
        keys = ['a', 'ab', 'b', 'bb']
        c1 = {kk: dpsi1(var[kk]) for kk in keys}
        c3 = {kk: dpsi3(var[kk]) for kk in keys}
        conjmap = {'a': 'ab', 'ab': 'a', 'b': 'bb', 'bb': 'b'}
        rows = [[c1[kk] for kk in keys], [c3[kk] for kk in keys],
                [J.conj(c1[conjmap[kk]]) for kk in keys], [J.conj(c3[conjmap[kk]]) for kk in keys]]
        rhs = [-P['Psi1'], -P['Psi3'], -J.conj(P['Psi1']), -J.conj(P['Psi3'])]
        a, ab, b, bb = solve_lin(J, rows, rhs, k)
        l, n, m, mb = F.l, F.n, F.m, F.mb
        # rotation about l with a: m -> m + abar l, n -> n + a m + abar mbar + a abar l
        m1 = [m[i] + mk(J, ab, l[i], k) for i in range(4)]
        n1 = [n[i] + mk(J, a, m[i], k) + mk(J, ab, mb[i], k) + mk(J, mk(J, a, ab, k), l[i], k) for i in range(4)]
        mb1 = [J.conj(c) for c in m1]
        # rotation about n with b: m -> m + b n, l -> l + bbar m + b mbar + b bbar n
        m2 = [m1[i] + mk(J, b, n1[i], k) for i in range(4)]
        l2 = [l[i] + mk(J, bb, m1[i], k) + mk(J, b, mb1[i], k) + mk(J, mk(J, b, bb, k), n1[i], k) for i in range(4)]
        F = Frame(J, l2, n1, m2, k)
    return F, iters


# ----------------------------------------------------------------------------------------------------------
# Kerr in Plebanski-Carter form (signature +,-,-,-), coordinates (tc, sg, pp, r)
# ----------------------------------------------------------------------------------------------------------
tc, sg, pp, r = sp.symbols('tc sg pp r')
PAR = sp.Symbol('tau_par')
KERR_K = sp.Rational(9, 25)            # k = a^2, a = 3/5
KERR_M = sp.Rational(13, 20)           # M
EVENT = ['0', '0', '12/25', '144/125']  # (tc, sg, pp, r)


def kerr(k, mass, eps=1):
    k, mass, eps = sp.sympify(k), sp.sympify(mass), sp.sympify(eps)
    syms = [tc, sg, pp, r]
    p = pp
    Q = k - 2 * mass * r + eps * r**2
    P = k - eps * p**2
    rho2 = r**2 + p**2
    gPD = sp.zeros(4, 4)
    gPD[0, 0] = (-Q + P) / rho2
    gPD[0, 1] = gPD[1, 0] = (Q * p**2 + P * r**2) / rho2
    gPD[1, 1] = (-Q * p**4 + P * r**4) / rho2
    gPD[2, 2] = rho2 / P
    gPD[3, 3] = rho2 / Q
    g = -gPD
    l = [r**2, -1, 0, Q]
    n = [c / (2 * Q * rho2) for c in [r**2, -1, 0, -Q]]
    sP = sp.Pow(P, sp.Rational(1, 2))
    rh = sp.Pow(rho2, sp.Rational(1, 2))
    e2 = [0, 0, sP / rh, 0]
    e3 = [p**2 / (rh * sP), 1 / (rh * sP), 0, 0]
    w = (1 + sp.I) / 2
    m = [w * (e2[i] + sp.I * e3[i]) for i in range(4)]
    return syms, g, l, n, m


# two null-wave data (definition used): wave data (c, al, be)
WAVES = [dict(c=sp.Rational(1, 2) + sp.I / 3, al=1, be=sp.Rational(1, 2)),
         dict(c=-sp.Rational(1, 3) + sp.I, al=sp.Rational(1, 2), be=-1)]


def build_seed(K, TT, kerrpar=False):
    k = KERR_K + PAR / 8 if kerrpar else KERR_K
    syms, g, l, n, m = kerr(k, KERR_M)
    par = PAR if kerrpar else None
    J = JetCtx(EVENT, K, TT)
    gj = [[J.from_expr(g[a, b], syms, par) for b in range(4)] for a in range(4)]
    F = Frame(J, [J.from_expr(c, syms, par) for c in l], [J.from_expr(c, syms, par) for c in n],
              [J.from_expr(c, syms, par) for c in m], K - 2)
    return J, gj, F


def frame_values(J, F):
    return [[J.val(c) for c in V] for V in (F.l, F.n, F.m, F.mb)]


def wave_theta(g0p, Fv, waves, j):
    """curvature elements R^w_abcd = k_a k_c A_bd - k_a k_d A_bc - k_b k_c A_ad + k_b k_d A_ac (real rational) of null waves
    with wave covector k = (l + cbar m + c mbar + c cbar n)_lowered and polarisation A built from mp = m + c n."""
    G = sp.Matrix(4, 4, lambda a, b: g0p[a][b])
    lv, nv, mv, mbv = [sp.Matrix(v) for v in Fv]
    low = lambda V: G * V
    klist, Rlist = [], []
    for w in waves:
        c = sp.nsimplify(w['c'])
        cb = sp.conjugate(c)
        k = lv + cb * mv + c * mbv + c * cb * nv
        mp = mv + c * nv
        mpb = mbv + cb * nv
        kl, mpl, mpbl = low(k), low(mp), low(mpb)
        A = w['al'] * (mpl * mpl.T + mpbl * mpbl.T) + w['be'] * sp.I * (mpl * mpl.T - mpbl * mpbl.T)
        A = A.applyfunc(sp.expand)
        kl = kl.applyfunc(sp.expand)
        assert all(sp.im(x) == 0 for x in list(A) + list(kl)), 'non-real null-wave data'
        A = A.applyfunc(lambda x: sp.Rational(sp.re(x)))
        kf = [sp.Rational(sp.re(x)) for x in kl]
        R = {}
        for a, b, cc, d in itertools.product(range(4), repeat=4):
            R[(a, b, cc, d)] = kf[a] * kf[cc] * A[b, d] - kf[a] * kf[d] * A[b, cc] - kf[b] * kf[cc] * A[a, d] + kf[b] * kf[d] * A[a, cc]
        klist.append(kf)
        Rlist.append(R)
    return klist, Rlist


def rinv_poly(J, klist, Rlist, d):
    """h_{mu nu} = -2/(d(d+1) j!) sum_w (k.x)^j R_{mu a nu b} x^a x^b  (j = d-2; homogeneous of degree d in x)"""
    j = d - 2
    coef = sp.Rational(-2) / (d * (d + 1) * sp.factorial(j))
    X = J.x
    h = [[J.zero for _ in range(4)] for _ in range(4)]
    for kf, R in zip(klist, Rlist):
        kx = sum((J.c(kf[a]) * X[a] for a in range(4)), J.zero)
        kxj = J.one
        for _ in range(j):
            kxj = kxj * kx
        for mu in range(4):
            for nu in range(4):
                q = J.zero
                for a in range(4):
                    for b in range(4):
                        v = R[(mu, a, nu, b)]
                        if v != 0:
                            q = q + J.c(v) * X[a] * X[b]
                h[mu][nu] = h[mu][nu] + J.c(coef) * kxj * q
    return h


def ricci_low_nonzero(J, G, maxdeg=2):
    Ric = G.ricci()
    return [((b, d), m_, str(J.num(c))) for b in range(4) for d in range(4) for m_, c in Ric[b][d].terms() if sum(m_[:4]) <= maxdeg and c != 0]


def at_p(J, p, k=0):
    return sp.expand(J.coef(p, ZERO4, k))


def jet_terms(J, p):
    return [[list(m_[:4]), str(J.num(c))] for m_, c in sorted(p.terms()) if c != 0]


def compute(kind, mutate=False, TT=2, K=4):
    """kind 'family': the trial family; kind 'control': the exact Kerr-parameter family k -> k + tau/8."""
    t0 = time.time()
    rec = dict(kind=kind)
    if kind == 'control':
        J, gj, F0 = build_seed(K, TT, kerrpar=True)
        Gf = Geometry(J, gj)
        Ff = F0
        F0 = Frame(J, [J.tcoef(c, 0) for c in F0.l], [J.tcoef(c, 0) for c in F0.n], [J.tcoef(c, 0) for c in F0.m], K - 2)
        G0 = Geometry(J, [[J.tcoef(gj[a][b], 0) for b in range(4)] for a in range(4)])
        rec['ricci_jet_nonzero_count'] = len(ricci_low_nonzero(J, Gf))
    else:
        J, gj, F0 = build_seed(K, TT)
        G0 = Geometry(J, gj)
        Fv = frame_values(J, F0)
        g0p = [[J.val(gj[a][b]) for b in range(4)] for a in range(4)]
        klist, Rlist = wave_theta(g0p, Fv, WAVES, 2)
        h = rinv_poly(J, klist, Rlist, 4)
        if mutate:
            # must-fail control: change one coefficient of the perturbation jet by 1
            h[0][0] = h[0][0] + J.one * J.x[2] * J.x[3] ** 3
            rec['mutation'] = 'h_00: coefficient of x2 x3^3 increased by 1'
        gt = [[gj[a][b] + J.t * h[a][b] for b in range(4)] for a in range(4)]
        Gf = Geometry(J, gt)
        rec['perturbation_h'] = {'%d%d' % (a, b): jet_terms(J, h[a][b]) for a in range(4) for b in range(a, 4)}
        rec['h_min_x_degree'] = min(sum(m_[:4]) for a in range(4) for b in range(4) for m_, c in h[a][b].terms() if c != 0)
        rec['h_max_x_degree'] = max(sum(m_[:4]) for a in range(4) for b in range(4) for m_, c in h[a][b].terms() if c != 0)
        rec['null_wave_k_lower'] = [[str(x) for x in kf] for kf in klist]
        rec['ricci_jet_nonzero_count'] = len(ricci_low_nonzero(J, Gf))
        Ff = normalise(Gf, F0)
        Ff, it = transverse(Gf, Ff)
        rec['transverse_newton_iterations'] = it
    # frame at the event
    rec['tetrad_at_event'] = {nm: [str(J.val(c)) for c in V] for nm, V in (('l', F0.l), ('n', F0.n), ('m', F0.m))}
    gdf = gram_defect(Gf, Ff)
    rec['family_frame_gram_defect_zero'] = all(v == 0 for row in gdf for v in row)
    Cf = weyl_frame(Gf, Ff)
    Pf = psis(Cf, J)
    rec['family_Psi1_Psi3_zero'] = (Pf['Psi1'] == 0 and Pf['Psi3'] == 0)
    scf = spin_coeffs(Gf, Ff)
    sc0 = spin_coeffs(G0, F0)
    cj = J.conj
    ops = Ops(J, Ff)
    sgm, lm = scf['sigma'], scf['lam']
    lmb = cj(lm)
    # route 1: direct
    Cmb = (ops.Dl(sgm, 0) + mk(J, -3 * scf['gamma'] + cj(scf['gamma']) + scf['mu'] - cj(scf['mu']), sgm, 0)
           + ops.D(lmb, 0) + mk(J, 3 * cj(scf['eps']) - scf['eps'] + scf['rho'] - cj(scf['rho']), lmb, 0))
    r1 = at_p(J, Cmb, 1)
    # route 2: background operators on the tau^1 coefficients of sigma and lambda
    ops0 = Ops(J, F0)
    sgd, lmd = J.tcoef(sgm, 1), J.tcoef(lm, 1)
    lmdb = cj(lmd)
    C2 = (ops0.Dl(sgd, 0) + mk(J, -3 * sc0['gamma'] + cj(sc0['gamma']) + sc0['mu'] - cj(sc0['mu']), sgd, 0)
          + ops0.D(lmdb, 0) + mk(J, 3 * cj(sc0['eps']) - sc0['eps'] + sc0['rho'] - cj(sc0['rho']), lmdb, 0))
    r2 = at_p(J, C2)
    # route 3: d/dtau (eth S - S T)
    S = tr(J, scf['tau'] + cj(scf['pi']), 1)
    T = tr(J, scf['tau'] - cj(scf['pi']), 1)
    ethS = ops.dl(S, 0) - mk(J, scf['beta'] - cj(scf['alpha']), S, 0)
    r3 = at_p(J, ethS - mk(J, S, T, 0), 1)
    rec['values'] = dict(route1_direct=str(sp.expand(r1)), route2_background_operators=str(sp.expand(r2)),
                         route3_eth_S_minus_S_T=str(sp.expand(r3)),
                         sigma_dot_at_event=str(at_p(J, sgm, 1)), lambda_dot_at_event=str(at_p(J, lm, 1)),
                         S0=str(at_p(J, S, 0)), Cmb_at_tau0=str(at_p(J, Cmb, 0)),
                         Cmb_tau2_coefficient=str(at_p(J, Cmb, 2)))
    rec['exact'] = dict(route1=r1, route2=r2, route3=r3)
    rec['seconds'] = round(time.time() - t0, 1)
    return rec


def main():
    mutate = '--mutate' in sys.argv
    ok_all = True
    print('Python', sys.version.split()[0], '| SymPy', sp.__version__, '| platform', platform.platform())
    print('Kerr (Plebanski-Carter form, signature +,-,-,-), k = a^2 = 9/25 (a = 3/5), M = 13/20, '
          'coordinates (tc, sg, pp, r), event (0, 0, 12/25, 144/125)')
    print('trial metric g(tau) = (x-jet of Kerr to degree 4) + tau h, h = homogeneous quartic from two null waves, '
          'jets to x-degree 4, tau-degree 2; mutate =', mutate)
    rec = compute('family', mutate=mutate)
    print('tetrad at the event (components in (tc, sg, pp, r)):')
    for nm, v in rec['tetrad_at_event'].items():
        print('  %s = %s' % (nm, v))
    print('null-wave covectors k (lower index):', rec['null_wave_k_lower'])
    print('perturbation jet h_{mu nu} (monomial exponents of x0..x3, coefficient):')
    for key, terms in rec['perturbation_h'].items():
        print('  h%s: %d terms: %s' % (key, len(terms), terms))
    print('h x-degrees: min %d, max %d  -> metric 3-jet at the event equals Kerr\'s for every tau: %s'
          % (rec['h_min_x_degree'], rec['h_max_x_degree'], rec['h_min_x_degree'] >= 4))
    print('Ricci jet through x-degree 2: %d nonzero coefficients (vacuum condition)' % rec['ricci_jet_nonzero_count'])
    print('family tetrad normalised: %s ; Psi1 = Psi3 = 0 through x-degree 2: %s ; Newton iterations: %d'
          % (rec['family_frame_gram_defect_zero'], rec['family_Psi1_Psi3_zero'], rec['transverse_newton_iterations']))
    v = rec['values']
    print('dCmb route 1 (direct)                    :', v['route1_direct'])
    print('dCmb route 2 (background operators)      :', v['route2_background_operators'])
    print('dCmb route 3 (d/dtau (eth S - S T))      :', v['route3_eth_S_minus_S_T'])
    print('sigma-dot, lambda-dot at the event       :', v['sigma_dot_at_event'], ',', v['lambda_dot_at_event'])
    print('Cmb at tau = 0 ; tau^2 coefficient ; S0  :', v['Cmb_at_tau0'], ';', v['Cmb_tau2_coefficient'], ';', v['S0'])
    print('printed value                            :', sp.expand(PRINTED))
    ex = rec['exact']
    agree = all(sp.expand(ex[k] - PRINTED) == 0 for k in ('route1', 'route2', 'route3'))
    print('FIRST VARIATION: %s' % ('AGREES' if agree else 'DIFFERS'))
    out = dict(statement='first variation of the combination (the bracket on the right) at the event, axis frame',
               printed_value=str(sp.expand(PRINTED)), mutate=mutate, agrees=agree,
               family={k: v_ for k, v_ in rec.items() if k not in ('exact',)})
    control = None
    if not mutate:
        crec = compute('control')
        print('CONTROL (exact Kerr-parameter family k -> 9/25 + tau/8, same code path): dCmb route 1 = %s, route 2 = %s, '
              'route 3 = %s' % (crec['values']['route1_direct'], crec['values']['route2_background_operators'],
                                crec['values']['route3_eth_S_minus_S_T']))
        print('CONTROL dCmb = 0: %s' % ('AGREES' if sp.expand(crec['exact']['route1']) == 0 else 'DIFFERS'))
        control = crec
        out['control_kerr_parameter_family'] = dict(
            dCmb_route1=crec['values']['route1_direct'], zero=sp.expand(crec['exact']['route1']) == 0,
            ricci_jet_nonzero_count=crec['ricci_jet_nonzero_count'])
        ok_all = ok_all and sp.expand(crec['exact']['route1']) == 0
    out['versions'] = dict(python=sys.version, sympy=sp.__version__, platform=platform.platform())
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'first_variation_witness.json')
    if not mutate:
        with open(path, 'w') as f:
            json.dump(out, f, indent=1)
        print('wrote', path)
    else:
        print('mutated run: first_variation_witness.json not written')
    sys.exit(0 if (agree and ok_all) else 1)


if __name__ == '__main__':
    main()
