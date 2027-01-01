"""The two accelerating type-D vacuum events R = 1, 2 that limit the two vacuum families of the stable-recovery
proposition: metric, Ricci flatness, principal tetrad, and every printed number attached to the two events.

Paper, appendix of the local analytic realizations:
    "At $t=0$ the radii $R=1,2$ label different accelerating type-D vacua. In the normalized rotating form of
    Griffiths and Podolsk\\'y \\cite{gp}, their acceleration and twist parameters are one, their mass parameter
    is $R^3/8$, their NUT parameter is zero, and the remaining constants are $R^4$ and $R^2/4+R^6$. At
    $p=0,\\ r=R$ these metrics give precisely the common longitudinal data and the different mixed
    coefficients used in Section~\\ref{sec:survives}."
The paper prints the metric, the assignment of the two remaining constants, the null legs (dr(l) < 0), the
orientation of the chart and the cube-root sheet (appendix "Analytic vacuum realization of the optical
counterexample"). The script uses them as printed (lines marked "choice:"), checks Ricci = 0 identically, computes every printed value
for R = 1 and R = 2 and compares it exactly with the printed value. It also reports what the other assignment
of the two remaining constants gives, and how each printed sign depends on the tetrad class.
Exact arithmetic throughout (SymPy); the comparison of two numbers is exact (difference simplified to zero, or
its minimal polynomial over Q equal to x).

Run: python3 accelerating_witnesses.py            (writes accelerating_witnesses.json beside itself)
     python3 accelerating_witnesses.py --mutate orientation_plus_i
         (control: the gate's orientation rule eps(l,n,m,mbar) = -i is replaced by +i; must report DIFFERS and
          exit 1; its JSON is written to the current working directory, not beside the script)
"""
import itertools
import json
import os
import sys
import time

import sympy as sp
from sympy import I, Rational, S, sqrt

T0 = time.time()
MUTATE = None
if len(sys.argv) > 1:
    if len(sys.argv) == 3 and sys.argv[1] == '--mutate' and sys.argv[2] in ('orientation_plus_i',):
        MUTATE = sys.argv[2]
    else:
        raise SystemExit('usage: accelerating_witnesses.py [--mutate orientation_plus_i]')
# paper: "Fix the orientation by $\varepsilon(l,n,m,\bar m)=-i$ and the Weyl sign by $\Psi_2=-M/r^3$ in
# Schwarzschild." (appendix "Bianchi reconstruction and Ricci rank certificate")
EPS_RULE = I if MUTATE == 'orientation_plus_i' else -I

XSYM = sp.Symbol('x')


def exact_equal(a, b):
    if isinstance(a, sp.MatrixBase) or isinstance(b, sp.MatrixBase):
        A, B = sp.Matrix(a), sp.Matrix(b)
        return A.shape == B.shape and all(exact_equal(A[i], B[i]) for i in range(len(A)))
    d = sp.simplify(sp.expand(sp.sympify(a) - sp.sympify(b)))
    if d == 0:
        return True
    try:
        return sp.minimal_polynomial(d, XSYM) == XSYM
    except Exception:
        return False


def clean(e):
    e = sp.simplify(sp.expand(e))
    return sp.simplify(sp.radsimp(e))


# ------------------------------------------------------------------ curvature conventions
# Signature (+---), null tetrad l.n = 1, m.mbar = -1 (paper: "Use signature (+---), with null tetrad
# l.n=1, m.mbar=-1"). Riemann R^a_{bcd} = d_c G^a_{db} - d_d G^a_{cb} + G^a_{ce} G^e_{db} - G^a_{de} G^e_{cb},
# Ricci R_{bd} = R^a_{bad}. In vacuum the Weyl tensor is the Riemann tensor. Psi_2 = s C(l,m,mbar,n) with the
# overall sign s fixed by the paper's rule Psi_2 = -M/r^3 on Schwarzschild (Kinnersley tetrad), computed below.

def christoffel(g, X):
    n = len(X)
    gi = g.inv().applyfunc(sp.cancel)
    dg = [[[sp.diff(g[a, b], X[c]) for c in range(n)] for b in range(n)] for a in range(n)]
    return [[[sp.cancel(sum(gi[a, d] * (dg[d][b][c] + dg[d][c][b] - dg[b][c][d]) for d in range(n)) / 2)
              for c in range(n)] for b in range(n)] for a in range(n)]


def riemann_up(G, X, a, b, c, d):
    n = len(X)
    return (sp.diff(G[a][d][b], X[c]) - sp.diff(G[a][c][b], X[d]) +
            sum(G[a][c][e] * G[e][d][b] - G[a][d][e] * G[e][c][b] for e in range(n)))


def weyl_sign():
    """s with Psi_2 = s C(l,m,mbar,n) = -M/r^3 on Schwarzschild, Kinnersley tetrad."""
    t, r, th, ph, M = sp.symbols('t r theta phi M', positive=True)
    X = [t, r, th, ph]
    f = 1 - 2 * M / r
    g = sp.diag(f, -1 / f, -r**2, -r**2 * sp.sin(th)**2)
    G = christoffel(g, X)
    l = [1 / f, S.One, S.Zero, S.Zero]
    n = [S.Half, -f / 2, S.Zero, S.Zero]
    m = [S.Zero, S.Zero, 1 / (sqrt(2) * r), I / (sqrt(2) * r * sp.sin(th))]
    mb = [S.Zero, S.Zero, 1 / (sqrt(2) * r), -I / (sqrt(2) * r * sp.sin(th))]
    C = 0
    for a, b, c, d in itertools.product(range(4), repeat=4):
        if l[a] == 0 or m[b] == 0 or mb[c] == 0 or n[d] == 0:
            continue
        C += sum(g[a, e] * riemann_up(G, X, e, b, c, d) for e in range(4)) * l[a] * m[b] * mb[c] * n[d]
    s = sp.simplify((-M / r**3) / sp.simplify(C))
    assert s in (S.One, -S.One)
    return s


S_WEYL = weyl_sign()

# ------------------------------------------------------------------ the metric
# choice: the "normalized rotating form of Griffiths and Podolsky" is taken as the vacuum (e = g = Lambda = 0)
# Plebanski-Demianski metric with acceleration alpha = 1 and twist omega = 1:
#   g = Omega^-2 [ Q/Sig (dt - p^2 ds)^2 - Sig/Q dr^2 - Sig/P dp^2 - P/Sig (dt + r^2 ds)^2 ],
#   P(p) = k + 2 n p - eps p^2 + 2 m p^3 - k p^4,
#   Q(r) = k - 2 m r + eps r^2 - 2 n r^3 - k r^4,       Omega = 1 - p r,  Sig = r^2 + p^2,
# coordinates (t, s, p, r), signature (+---). Paper: mass parameter m = R^3/8, NUT parameter n = 0.
# choice: "the remaining constants are R^4 and R^2/4+R^6" is read in the order (k, eps) = (R^4, R^2/4 + R^6),
# the order in which k and eps enter the normal form above; the other order is tested below.
t, s_, p, r = sp.symbols('t s p r', real=True)
X = [t, s_, p, r]
VAR = {2: p, 3: r}          # nothing depends on t, s


def metric(R, k, eps, nut=S.Zero, quartic_shift=S.Zero):
    m = R**3 / 8
    P = k + 2 * nut * p - eps * p**2 + 2 * m * p**3 - k * p**4
    Q = k - 2 * m * r + eps * r**2 - 2 * nut * r**3 - (k + quartic_shift) * r**4
    Om = 1 - p * r
    Sig = r**2 + p**2
    w0 = sp.Matrix([1, -p**2, 0, 0])
    w1 = sp.Matrix([1, r**2, 0, 0])
    dp = sp.Matrix([0, 0, 1, 0])
    dr = sp.Matrix([0, 0, 0, 1])
    g = (Q / Sig * w0 * w0.T - Sig / Q * dr * dr.T - Sig / P * dp * dp.T - P / Sig * w1 * w1.T) / Om**2
    return g.applyfunc(sp.cancel), P, Q, Om, Sig


def ricci_identically_zero(R, k, eps, quartic_shift=S.Zero):
    """Ricci tensor of the metric, computed in the field of rational functions Q(p, r): zero identically."""
    from sympy.polys.fields import field
    F, fp, fr = field((p, r), sp.QQ)
    g, P, Q, Om, Sig = metric(R, k, eps, quartic_shift=quartic_shift)
    G_ = [[F.from_expr(g[a, b]) if g[a, b] != 0 else F(0) for b in range(4)] for a in range(4)]
    det2 = G_[0][0] * G_[1][1] - G_[0][1] * G_[1][0]
    Z = F(0)
    gi = [[Z] * 4 for _ in range(4)]
    gi[0][0], gi[1][1], gi[0][1], gi[1][0] = G_[1][1] / det2, G_[0][0] / det2, -G_[0][1] / det2, -G_[1][0] / det2
    gi[2][2], gi[3][3] = 1 / G_[2][2], 1 / G_[3][3]
    fv = {2: fp, 3: fr}

    def D(f, c):
        return f.diff(fv[c]) if c in fv else Z
    dg = [[[D(G_[a][b], c) for c in range(4)] for b in range(4)] for a in range(4)]
    Gm = [[[sum((gi[a][d] * (dg[d][b][c] + dg[d][c][b] - dg[b][c][d]) for d in range(4)), Z) / 2 for c in range(4)]
           for b in range(4)] for a in range(4)]
    ok = True
    for b in range(4):
        for d in range(b, 4):
            v = sum((D(Gm[a][d][b], a) - D(Gm[a][a][b], d) +
                     sum((Gm[a][a][e] * Gm[e][d][b] - Gm[a][d][e] * Gm[e][a][b] for e in range(4)), Z)
                     for a in range(4)), Z)
            ok = ok and v == 0
    return ok


# ------------------------------------------------------------------ exact jets at the event
# A jet is the Taylor polynomial at the event p = 0, r = R in the increments (dp, dr), stored as
# {(i, j): coefficient of dp^i dr^j}; all coefficients exact. Order 3 for g, 2 for g^-1 and the tetrad, 1 for
# curvature and for the screen fields: enough for every first derivative used below.

def cnum(c):
    return sp.expand(sp.radsimp(sp.expand(c)))


def jet(expr, K, ev):
    out = {}
    for i in range(K + 1):
        for j in range(K + 1 - i):
            c = sp.diff(expr, p, i, r, j) if (i or j) else expr
            out[(i, j)] = cnum(sp.sympify(c).subs(ev) / (sp.factorial(i) * sp.factorial(j)))
    return out


def jK(A):
    return max(i + j for (i, j) in A)


def jadd(*As):
    K = min(jK(A) for A in As)
    return {key: cnum(sum(A.get(key, 0) for A in As)) for key in As[0] if key[0] + key[1] <= K}


def jscale(c, A):
    return {key: cnum(c * v) for key, v in A.items()}


def jmul(A, B):
    K = min(jK(A), jK(B))
    out = {(i, j): S.Zero for i in range(K + 1) for j in range(K + 1 - i)}
    for (i1, j1), a in A.items():
        if a == 0:
            continue
        for (i2, j2), b in B.items():
            if i1 + i2 + j1 + j2 <= K and b != 0:
                out[(i1 + i2, j1 + j2)] += a * b
    return {key: cnum(v) for key, v in out.items()}


def jconst(c, K):
    return {(i, j): (cnum(c) if (i, j) == (0, 0) else S.Zero) for i in range(K + 1) for j in range(K + 1 - i)}


def jder(A, c):
    """partial derivative along coordinate c (0..3); the jet loses one order."""
    K = jK(A) - 1
    if c not in VAR:
        return jconst(0, K)
    if c == 2:
        return {(i, j): cnum((i + 1) * A.get((i + 1, j), 0)) for i in range(K + 1) for j in range(K + 1 - i)}
    return {(i, j): cnum((j + 1) * A.get((i, j + 1), 0)) for i in range(K + 1) for j in range(K + 1 - i)}


def jtrunc(A, K):
    return {key: v for key, v in A.items() if key[0] + key[1] <= K}


def jseries(A, coeffs):
    """f(A) for f with Taylor coefficients coeffs about a0 = A(0): sum_n coeffs[n] (A - a0)^n."""
    K = jK(A)
    a0 = A[(0, 0)]
    u = dict(A)
    u[(0, 0)] = S.Zero
    out = jconst(coeffs[0], K)
    un = jconst(1, K)
    for nn in range(1, K + 1):
        un = jmul(un, u)
        out = jadd(out, jscale(coeffs[nn], un))
    return out


def jinv(A):
    a0 = A[(0, 0)]
    return jseries(A, [(-1)**nn / a0**(nn + 1) for nn in range(jK(A) + 1)])


def jsqrt(A):
    a0 = A[(0, 0)]
    return jseries(A, [sp.binomial(Rational(1, 2), nn) * sqrt(a0) / a0**nn for nn in range(jK(A) + 1)])


def val(A):
    return A[(0, 0)]


def grad_at(A):
    """coordinate partial derivatives (d_t, d_s, d_p, d_r) at the event."""
    return [S.Zero, S.Zero, A.get((1, 0), S.Zero), A.get((0, 1), S.Zero)]


def vfield(V):
    return [val(c) for c in V]


def vadd(*Vs):
    return [jadd(*[V[a] for V in Vs]) for a in range(4)]


def vscale(c, V):
    return [jmul(c, x) if isinstance(c, dict) else jscale(c, x) for x in V]


def event_quantities(R, k, eps, drl, dtl, chart):
    """All event quantities in one tetrad class.
    drl = sign of dr(l), dtl = sign of dt(l) at the event: l is the one of +-k_+, +-k_- with these signs and n
    the other repeated direction with the same overall sign (so that l.n = 1);
    chart = +1: the chart orientation dt^ds^dr^dp is positive, chart = -1: negative.
    N is then fixed by the orientation rule eps(l, n, m, mbar) = EPS_RULE with m = (E + i N)/sqrt2."""
    g, P, Q, Om, Sig = metric(R, k, eps)
    ev = {p: S.Zero, r: R}
    QR = Q.subs(ev)
    gJ = [[jet(g[a, b], 3, ev) for b in range(4)] for a in range(4)]
    gi_sym = g.inv().applyfunc(sp.cancel)
    giJ = [[jet(gi_sym[a, b], 2, ev) for b in range(4)] for a in range(4)]
    dgJ = [[[jder(gJ[a][b], c) for c in range(4)] for b in range(4)] for a in range(4)]
    Z2 = jconst(0, 2)
    GJ = [[[jscale(S.Half, jadd(Z2, *[jmul(giJ[a][d], jadd(dgJ[d][b][c], dgJ[d][c][b], jscale(-1, dgJ[b][c][d])))
                                       for d in range(4)])) for c in range(4)] for b in range(4)] for a in range(4)]
    G0 = [[[val(GJ[a][b][c]) for c in range(4)] for b in range(4)] for a in range(4)]
    Z1 = jconst(0, 1)

    def RupJ(a, b, c, d):   # R^a_{bcd} = d_c G^a_db - d_d G^a_cb + G^a_ce G^e_db - G^a_de G^e_cb  (order 1)
        return jadd(jder(GJ[a][d][b], c), jscale(-1, jder(GJ[a][c][b], d)), Z1,
                    *[jadd(jmul(GJ[a][c][e], GJ[e][d][b]), jscale(-1, jmul(GJ[a][d][e], GJ[e][c][b]))) for e in range(4)])
    ricci_jet_zero = all(all(v == 0 for v in jadd(Z1, *[RupJ(a, b, a, d) for a in range(4)]).values())
                         for b in range(4) for d in range(b, 4))
    X0 = [r**2 / Sig, -1 / Sig, S.Zero, S.Zero]     # dual to dt - p^2 ds, annihilated by dt + r^2 ds
    X1 = [p**2 / Sig, 1 / Sig, S.Zero, S.Zero]      # dual to dt + r^2 ds, annihilated by dt - p^2 ds
    drv = [S.Zero, S.Zero, S.Zero, S.One]
    dpv = [S.Zero, S.Zero, S.One, S.Zero]
    # choice: the two repeated principal null directions of the Plebanski-Demianski metric,
    #   k_pm = Omega (sqrt(Sig/Q) X0 pm sqrt(Q/Sig) d_r)/sqrt2   (Q > 0 at the event),
    #   k_pm = Omega (pm sqrt(Sig/|Q|) X0 + sqrt(|Q|/Sig) d_r)/sqrt2   (Q < 0 at the event),
    # with k_+ . k_- = 1; l and n are these two (or minus these two), selected by the signs of dr(l), dt(l).
    if QR > 0:
        kp = [Om * (sqrt(Sig / Q) * X0[a] + sqrt(Q / Sig) * drv[a]) / sqrt(2) for a in range(4)]
        km = [Om * (sqrt(Sig / Q) * X0[a] - sqrt(Q / Sig) * drv[a]) / sqrt(2) for a in range(4)]
    else:
        kp = [Om * (sqrt(-Sig / Q) * X0[a] + sqrt(-Q / Sig) * drv[a]) / sqrt(2) for a in range(4)]
        km = [Om * (-sqrt(-Sig / Q) * X0[a] + sqrt(-Q / Sig) * drv[a]) / sqrt(2) for a in range(4)]
    sel = None
    for base, other in ((kp, km), (km, kp)):
        for sg in (1, -1):
            v = [sp.sympify(sg * c).subs(ev) for c in base]
            if sp.sign(v[3]) == drl and sp.sign(v[0]) == dtl:
                sel = ([sg * c for c in base], [sg * c for c in other])
    l_s, n_s = sel
    lJ = [jet(c, 2, ev) for c in l_s]
    nJ = [jet(c, 2, ev) for c in n_s]
    epJ = [jet(Om * sqrt(P / Sig) * c, 2, ev) for c in dpv]     # unit screen legs of the chart
    e1J = [jet(Om * sqrt(Sig / P) * c, 2, ev) for c in X1]
    g0 = sp.Matrix(4, 4, lambda a, b: val(gJ[a][b]))

    def ip0(A, B):
        return cnum(sum(g0[a, b] * A[a] * B[b] for a in range(4) for b in range(4)))

    def ipJ(A, B):          # g(A, B) as a jet
        K = min(jK(A[0]), jK(B[0]))
        return jadd(jconst(0, K), *[jmul(jmul(jtrunc(gJ[a][b], K), A[a]), B[b])
                                     for a in range(4) for b in range(4)])

    def nab(V, W):          # (nabla_V W)^a at the event; V a vector at the event, W a jet field
        return [cnum(sum(V[b] * grad_at(W[a])[b] for b in range(4)) +
                     sum(G0[a][b][c] * V[b] * val(W[c]) for b in range(4) for c in range(4))) for a in range(4)]

    def der(F, V):          # V(F) at the event for a scalar jet F
        gr = grad_at(F)
        return cnum(sum(V[b] * gr[b] for b in range(4)))

    def lie(A, B):          # [A, B] as a jet field (one order lower)
        return [jadd(*[jadd(jmul(jtrunc(A[b], jK(A[b]) - 1), jder(B[a], b)),
                            jscale(-1, jmul(jtrunc(B[b], jK(B[b]) - 1), jder(A[a], b)))) for b in range(4)])
                for a in range(4)]

    lp, npt = vfield(lJ), vfield(nJ)
    assert ip0(lp, lp) == 0 and ip0(npt, npt) == 0 and ip0(lp, npt) == 1
    # paper: "the screen projection of [l,n]=\nabla_l n-\nabla_n l"; "Choose $E=B/|B|$, where
    # $|B|=\sqrt{-g(B,B)}$, and take $N$ to be the perpendicular unit direction in the oriented screen, with
    # $m=(E+iN)/\sqrt2$."
    Bf = lie(lJ, nJ)                                            # order 1
    l1 = [jtrunc(c, 1) for c in lJ]
    n1 = [jtrunc(c, 1) for c in nJ]
    Bs = vadd(Bf, vscale(jscale(-1, ipJ(Bf, n1)), l1), vscale(jscale(-1, ipJ(Bf, l1)), n1))
    absB = jsqrt(jscale(-1, ipJ(Bs, Bs)))
    Ef = vscale(jinv(absB), Bs)
    ep1 = [jtrunc(c, 1) for c in epJ]
    e11 = [jtrunc(c, 1) for c in e1J]
    a_ = jscale(-1, ipJ(Ef, ep1))
    b_ = jscale(-1, ipJ(Ef, e11))
    Nf0 = vadd(vscale(jscale(-1, b_), ep1), vscale(a_, e11))  # unit, orthogonal to E, in the screen
    Ept, N0pt = vfield(Ef), vfield(Nf0)
    # orientation: eps(l,n,E,N) = sqrt|g| det[l n E N] with rows ordered (t, s, r, p) for chart = +1,
    # (t, s, p, r) for chart = -1; eps(l,n,m,mbar) = -i eps(l,n,E,N) for m = (E + iN)/sqrt2.
    sq = sqrt(sp.Abs(cnum(g0.det())))
    order = [0, 1, 3, 2] if chart == 1 else [0, 1, 2, 3]

    def eps4(A, B, C, D):
        return cnum(sq * sp.Matrix([[v[i] for v in (A, B, C, D)] for i in order]).det())
    e0 = eps4(lp, npt, Ept, N0pt)
    sN = 1 if exact_equal(-I * e0, EPS_RULE) else -1
    Nf = vscale(sN, Nf0)
    Npt = vfield(Nf)
    m = [cnum((Ept[a] + I * Npt[a]) / sqrt(2)) for a in range(4)]
    mb = [cnum((Ept[a] - I * Npt[a]) / sqrt(2)) for a in range(4)]
    eps_lnmmb = eps4(lp, npt, m, mb)
    # NP spin coefficients (+---): rho = g(m, nabla_mbar l), tau = g(m, nabla_n l), mu = -g(mbar, nabla_m n),
    # pi = -g(mbar, nabla_l n), kappa = g(m, nabla_l l), sigma = g(m, nabla_m l), nu = -g(mbar, nabla_n n),
    # lambda = -g(mbar, nabla_mbar n)
    rho = ip0(m, nab(mb, lJ))
    tau = ip0(m, nab(npt, lJ))
    mu = -ip0(mb, nab(m, nJ))
    pi = -ip0(mb, nab(lp, nJ))
    kappa = ip0(m, nab(lp, lJ))
    sigma = ip0(m, nab(m, lJ))
    nu = -ip0(mb, nab(npt, nJ))
    lam = -ip0(mb, nab(mb, nJ))
    # Psi_2 as a field: s C(l, mc, mcbar, n), mc a smooth screen leg of the same chirality as m at the event
    m0 = [(val(epJ[a]) + I * val(e1J[a])) / sqrt(2) for a in range(4)]
    chir = 1 if ip0(m, [sp.conjugate(c) for c in m0]) != 0 else -1
    mcJ = [jtrunc(jadd(epJ[a], jscale(I * chir, e1J[a])), 1) for a in range(4)]
    mcJ = [jscale(1 / sqrt(2), c) for c in mcJ]
    mcbJ = [jscale(1 / sqrt(2), jtrunc(jadd(epJ[a], jscale(-I * chir, e1J[a])), 1)) for a in range(4)]
    RupC = {}
    Cf = jconst(0, 1)
    for a, b, c, d in itertools.product(range(4), repeat=4):
        if (all(v == 0 for v in l1[a].values()) or all(v == 0 for v in mcJ[b].values()) or
                all(v == 0 for v in mcbJ[c].values()) or all(v == 0 for v in n1[d].values())):
            continue
        if (b, c, d) not in RupC:
            RupC[(b, c, d)] = [RupJ(e, b, c, d) for e in range(4)]
        Rl = jadd(Z1, *[jmul(jtrunc(gJ[a][e], 1), RupC[(b, c, d)][e]) for e in range(4)])
        Cf = jadd(Cf, jmul(jmul(jmul(Rl, l1[a]), mcJ[b]), jmul(mcbJ[c], n1[d])))
    Psi2J = jscale(S_WEYL, Cf)
    Psi2 = cnum(val(Psi2J))
    dlog = {nm: cnum(der(Psi2J, V) / Psi2) for nm, V in (('D', lp), ('Delta', npt), ('delta', m),
                                                          ('deltabar', mb), ('E', Ept), ('N', Npt))}
    # tetrad-free gradient square of log Psi2 (for the intrinsic mass reading)
    gi0 = g0.inv()
    grad = [cnum(x / Psi2) for x in grad_at(Psi2J)]
    gradsq = cnum(sum(gi0[i, j] * grad[i] * grad[j] for i in range(4) for j in range(4)))
    # screen readings
    absBp = val(absB)
    NabsB = der(absB, Npt)
    NlogB = cnum(NabsB / absBp)
    ElogB = cnum(der(absB, Ept) / absBp)
    om_E = -ip0(nab(Ept, Ef), Npt)            # paper: "\omega_{\rm scr}(E)=-g(\nabla_E E,N)"
    om_N = -ip0(nab(Npt, Ef), Npt)
    BN = vfield(lie(Bs, Nf))
    gBNE = cnum(ip0(BN, Ept) / absBp)          # g([B,N],E)/|B|
    S_bracket = -ip0(vfield(Bs), m)            # paper: "S=-g(B,m)=\tau+\bar\pi"
    # w = (-1/Psi_2)^(1/3) on the real branch; dw = -(w/3) dlog Psi_2 (paper, appendix on the mass scalar)
    w = clean((-1 / Psi2)**Rational(1, 3))
    Dw, Dlw, Nw, Ew = [clean(-w / 3 * dlog[q]) for q in ('D', 'Delta', 'N', 'E')]
    return dict(Q_at_event=clean(QR), P_at_event=clean(P.subs(ev)), rho=clean(rho), mu=clean(mu), tau=clean(tau),
                pi=clean(pi), kappa=clean(kappa), sigma=clean(sigma), nu=clean(nu), lam=clean(lam), absB=clean(absBp),
                B_minus_2E=[cnum(vfield(Bs)[a] - 2 * Ept[a]) for a in range(4)], Psi2=clean(Psi2),
                dlog={kk: clean(vv) for kk, vv in dlog.items()}, gradsq_logPsi2=clean(gradsq), N_absB=clean(NabsB),
                N_log_absB=clean(NlogB), E_log_absB=clean(ElogB), omega_scr_E=clean(om_E), omega_scr_N=clean(om_N),
                gBNE_over_absB=clean(gBNE), S_bracket=clean(S_bracket), w=w, Dw=Dw, Deltaw=Dlw, Nw=Nw, Ew=Ew,
                eps_lnmmb=clean(eps_lnmmb), dr_l=sp.sign(lp[3]), dt_l=sp.sign(lp[0]), chirality=chir,
                ricci_jet_zero=ricci_jet_zero)


def readings(q):
    """Derived readings from one event_quantities record."""
    N = q['dlog']['N']
    return dict(N_log_absPsi2=clean(sp.re(N)), N_arg_Psi2=clean(sp.im(N)),
                # paper Eq. (optmass) and the appendix formula Re[2/w - 2 Dw Delta w + (Nw)^2]
                K_frame=clean(sp.re(2 / q['w'] - 2 * q['Dw'] * q['Deltaw'] + q['Nw']**2)),
                K_optical=clean(sp.re(2 / q['w'] + 2 * q['w']**2 * q['rho'] * q['mu'] +
                                      q['w']**2 / 4 * (q['gBNE_over_absB'] - I * q['absB'])**2)),
                # paper Eq. (mass): K = Re[2/w - g^{-1}(dw, dw)], with dw = -(w/3) dlog Psi_2
                K_intrinsic=clean(sp.re(2 / q['w'] - q['w']**2 / 9 * q['gradsq_logPsi2'])))


def internal_checks(q):
    d = q['dlog']
    return {
        # paper Eq. (long): "(D,\Delta,\delta,\bar\delta)\log\Psi_2=(3\rho,-3\mu,3\tau,-3\pi)"
        'eq_long': all(exact_equal(x, y) for x, y in ((d['D'], 3 * q['rho']), (d['Delta'], -3 * q['mu']),
                                                       (d['delta'], 3 * q['tau']), (d['deltabar'], -3 * q['pi']))),
        # paper: "S=-g(B,m)=\tau+\bar\pi" and "S=|B|/\sqrt2 is real and positive"
        'S_eq_tau_plus_pibar': exact_equal(q['S_bracket'], q['tau'] + sp.conjugate(q['pi'])),
        'S_eq_absB_over_sqrt2': exact_equal(q['S_bracket'], q['absB'] / sqrt(2)),
        # paper Eq. (screen): "E(\log\Psi_2)=0, N(\log\Psi_2)=\frac32(g([B,N],E)/|B|-i|B|)"
        'eq_screen': exact_equal(d['E'], 0) and exact_equal(d['N'], Rational(3, 2) * (q['gBNE_over_absB'] - I * q['absB'])),
        # paper: "N(\log|\Psi_2|)=3\sqrt2\,\Imag\tau"
        'N_log_absPsi2_eq_3sqrt2_Im_tau': exact_equal(sp.re(d['N']), 3 * sqrt(2) * sp.im(q['tau'])),
        # paper: "\sqrt2(\tau-\bar\pi)=E\log|B|-\omega_{\rm scr}(N)+i[N\log|B|+\omega_{\rm scr}(E)]"
        'screen_split': exact_equal(sqrt(2) * (q['tau'] - sp.conjugate(q['pi'])),
                                    q['E_log_absB'] - q['omega_scr_N'] + I * (q['N_log_absB'] + q['omega_scr_E'])),
        # Goldberg-Sachs on the repeated rays
        'kappa_sigma_nu_lambda_zero': all(exact_equal(q[x], 0) for x in ('kappa', 'sigma', 'nu', 'lam')),
        # paper: "the established identity |\tau|=|\pi|"
        'abs_tau_eq_abs_pi': exact_equal(sp.Abs(q['tau'])**2, sp.Abs(q['pi'])**2),
        # the Ricci tensor recomputed from the jets at the event (first order) vanishes
        'ricci_jet_zero_at_event': bool(q['ricci_jet_zero']),
    }


def printed_values(R):
    # paper locations quoted next to each entry in PRINTED_LINES below
    return {
        'Psi2': -Rational(1, 8), 'rho': 1 / sqrt(2), 'mu': 1 / sqrt(2), 'absB (B=2E)': S(2),
        'B - 2E (vector)': S.Zero, 'tau': (1 - I * R**2) / sqrt(2), 'pi': (1 - I * R**2) / sqrt(2),
        'N|B|': -2 * R**2, 'N log|Psi2| (magnitude slope)': -3 * R**2, 'N arg Psi2 (phase slope)': S(-3),
        'w': S(2), 'Dw': -sqrt(2), 'Delta w': sqrt(2), 'Nw': 2 * (R**2 + I),
        'K = Re[2/w - 2 Dw Delta w + (Nw)^2]': 1 + 4 * R**4, 'K (mass reading 5, 65)': S(5) if R == 1 else S(65),
        'K by Eq. (optmass)': S(5) if R == 1 else S(65), 'K by Eq. (mass), tetrad-free': S(5) if R == 1 else S(65),
    }


PRINTED_LINES = {
    'Psi2': 'Prop. 8 (Sec. 6.2); App. C', 'rho': 'Sec. 6.2, text after Prop. 8', 'mu': 'Sec. 6.2, text after Prop. 8',
    'absB (B=2E)': 'Sec. 6.2, text after Prop. 8; |B| = 2: App. C, proof of the second half of Prop. 8 ("its length being 2")',
    'B - 2E (vector)': 'Sec. 6.2, text after Prop. 8', 'tau': 'Sec. 6.2, text after Prop. 8; App. C',
    'pi': 'Sec. 6.2, text after Prop. 8; App. C',
    'N|B|': 'Prop. 8 (Sec. 6.2), neighbouring station; Sec. 10, text after Prop. 22; App. C, proof of the second half of Prop. 8',
    'N log|Psi2| (magnitude slope)': 'Sec. 6.2, text after Prop. 8 (and App. B.1 at R=1)',
    'N arg Psi2 (phase slope)': 'Sec. 6.2, text after Prop. 8', 'w': 'App. E.2',
    'Dw': 'App. E.2', 'Delta w': 'App. E.2', 'Nw': 'App. E.2', 'K = Re[2/w - 2 Dw Delta w + (Nw)^2]': 'App. E.2 (1+4R^4)',
    'K (mass reading 5, 65)': 'Sec. 6.2; Sec. 9.2; Sec. 10, text after Prop. 22; App. J.3, Table 12',
    'K by Eq. (optmass)': 'Sec. 9.2 (via Eq. (21), Prop. 18)',
    'K by Eq. (mass), tetrad-free': 'Sec. 6.2 (via Eq. (17), Prop. 12)',
    'R=1: N log|B|': 'App. B.1', 'R=1: omega_scr(E)': 'App. B.1', 'R=1: (3/2)(N log|B| + omega_scr(E))': 'App. B.1',
    'gradient difference -9 e^3': 'Prop. 8 (Sec. 6.2); App. C', 'df = 3 e^3 maps tau, pi (R=1) to tau, pi (R=2)': 'App. C',
    'station slope difference -6': 'Prop. 8 (Sec. 6.2), Eq. (13); App. C, proof of the second half of Prop. 8',
    'bound 11/2': 'Prop. 8 (Sec. 6.2), neighbouring station; App. C, proof of the second half of Prop. 8',
    'S = tau + pibar agrees at R = 1, 2': 'Sec. 6.2, text after Prop. 8',
    'extreme ratios -6t^2/(1-t^4), 6t^2/(1-t^4)': 'App. C (with Eq. (24) of App. A.2, h^2 = t^2, k^2 = -t^2 in the proof of the second half of Prop. 8, App. C)',
    'expansion differences (0,0,3a,-3a)': 'Prop. 8 (Sec. 6.2); App. C (two places)', 'direction determinant magnitude 8ca^2': 'App. C, the four directions',
}

# ------------------------------------------------------------------ run
report = {'conventions': {
    'signature': '(+---); l.n = 1, m.mbar = -1; NP spin coefficients rho = g(m, nabla_mbar l), tau = g(m, nabla_n l), '
                 'mu = -g(mbar, nabla_m n), pi = -g(mbar, nabla_l n)',
    'weyl_sign': 'Psi_2 = s C(l,m,mbar,n), s = %s fixed by Psi_2 = -M/r^3 on Schwarzschild (Kinnersley)' % S_WEYL,
    'metric': 'vacuum Plebanski-Demianski, alpha = omega = 1: g = Omega^-2[Q/Sig (dt - p^2 ds)^2 - Sig/Q dr^2 - '
              'Sig/P dp^2 - P/Sig (dt + r^2 ds)^2], P = k + 2n p - eps p^2 + 2m p^3 - k p^4, '
              'Q = k - 2m r + eps r^2 - 2n r^3 - k r^4, Omega = 1 - p r, Sig = r^2 + p^2; m = R^3/8, n = 0',
    'constants (stated order)': '(k, eps) = (R^4, R^2/4 + R^6); other order tested separately',
    'event': 'p = 0, r = R (t, s arbitrary); there Omega = 1, Sig = R^2, P = Q = R^4',
    'tetrad': 'l, n = the two repeated principal null directions +-Omega(sqrt(Sig/Q) X0 -+ sqrt(Q/Sig) d_r)/sqrt2 '
              'with X0 = (r^2 d_t - d_s)/Sig, l.n = 1; gate class: dr(l) < 0 (l points to decreasing r); both '
              'signs of dt(l) are run (l and n always lie in the same time cone, so either cone may be called '
              'future: the printed values do not depend on the time orientation once dr(l) < 0 is fixed)',
    'screen': 'B = screen projection of [l,n], E = B/|B|, m = (E + iN)/sqrt2 with N fixed by eps(l,n,m,mbar) = %s '
              'where eps = sqrt|g| dt^ds^dr^dp (chart orientation dt^ds^dr^dp positive)' % EPS_RULE,
    'w': 'w = (-1/Psi_2)^(1/3), real branch (w = 2); dw = -(w/3) dlog Psi_2',
    'e^3': 'the covector of the frame (U, e_1, E, N) with e^3(N) = 1 and zero on U, e_1, E',
}}
results = {}
ok_all = True
lines_out = []


def compare(label, computed, printed, line):
    global ok_all
    ag = exact_equal(computed, printed)
    ok_all = ok_all and ag
    v = 'AGREES' if ag else 'DIFFERS'
    lines_out.append('%-52s computed %-28s printed %-24s %s  (paper: %s)' % (label, sp.sstr(computed),
                                                                              sp.sstr(printed), v, line))
    return {'computed': sp.sstr(computed), 'printed': sp.sstr(printed), 'verdict': v, 'paper_lines': line}


ricci = {}
gate = {}
for R in (S(1), S(2)):
    k, eps = R**4, R**2 / 4 + R**6
    g, P, Q, Om, Sig = metric(R, k, eps)
    ricci[str(R)] = ricci_identically_zero(R, k, eps)
    # sanity of the Ricci check: changing one quartic coefficient (non-vacuum metric) is detected
    ricci_detects = not ricci_identically_zero(R, k, eps, quartic_shift=S.One)
    ok_all = ok_all and ricci[str(R)] and ricci_detects
    lines_out.append('R = %s: the Ricci check detects a non-vacuum change of one quartic coefficient: %s'
                     % (R, ricci_detects))
    lines_out.append('R = %s: (k, eps) = (%s, %s), m = %s; Ricci tensor identically zero: %s'
                     % (R, k, eps, R**3 / 8, ricci[str(R)]))
    gate[str(R)] = {}
    for tor in (1, -1):
        q = event_quantities(R, k, eps, drl=-1, dtl=tor, chart=1)
        rd = readings(q)
        ic = internal_checks(q)
        ok_all = ok_all and all(ic.values())
        comp = {'Psi2': q['Psi2'], 'rho': q['rho'], 'mu': q['mu'], 'absB (B=2E)': q['absB'],
                'B - 2E (vector)': sp.Matrix(q['B_minus_2E']).norm(), 'tau': q['tau'], 'pi': q['pi'],
                'N|B|': q['N_absB'], 'N log|Psi2| (magnitude slope)': rd['N_log_absPsi2'],
                'N arg Psi2 (phase slope)': rd['N_arg_Psi2'], 'w': q['w'], 'Dw': q['Dw'], 'Delta w': q['Deltaw'],
                'Nw': q['Nw'], 'K = Re[2/w - 2 Dw Delta w + (Nw)^2]': rd['K_frame'],
                'K (mass reading 5, 65)': rd['K_frame'], 'K by Eq. (optmass)': rd['K_optical'],
                'K by Eq. (mass), tetrad-free': rd['K_intrinsic']}
        pv = printed_values(R)
        lines_out.append('R = %s, tetrad with dr(l) < 0, dt(l) %s 0, chart dt^ds^dr^dp positive:'
                         % (R, '>' if tor == 1 else '<'))
        rec = {lab: compare('  ' + lab, comp[lab], pv[lab], PRINTED_LINES[lab]) for lab in pv}
        rec['internal_checks'] = {kk: bool(vv) for kk, vv in ic.items()}
        rec['eps(l,n,m,mbar)'] = sp.sstr(q['eps_lnmmb'])
        rec['not printed (for reference)'] = {
            'N log|B|': sp.sstr(q['N_log_absB']), 'omega_scr(E)': sp.sstr(q['omega_scr_E']),
            'omega_scr(N)': sp.sstr(q['omega_scr_N']), 'E log|B|': sp.sstr(q['E_log_absB']),
            'g([B,N],E)/|B|': sp.sstr(q['gBNE_over_absB']), 'dlog Psi2 on (l,n,E,N)':
                [sp.sstr(q['dlog'][x]) for x in ('D', 'Delta', 'E', 'N')], 'Ew': sp.sstr(q['Ew'])}
        if R == 1:
            rec['R=1: N log|B|'] = compare('  R=1: N log|B|', q['N_log_absB'], -1, PRINTED_LINES['R=1: N log|B|'])
            rec['R=1: omega_scr(E)'] = compare('  R=1: omega_scr(E)', q['omega_scr_E'], -1,
                                               PRINTED_LINES['R=1: omega_scr(E)'])
            rec['R=1: (3/2)(N log|B| + omega_scr(E))'] = compare(
                '  R=1: (3/2)(N log|B| + omega_scr(E))', Rational(3, 2) * (q['N_log_absB'] + q['omega_scr_E']), -3,
                PRINTED_LINES['R=1: (3/2)(N log|B| + omega_scr(E))'])
        gate[str(R)][tor] = (q, rec)
        lines_out.append('  internal identities of the paper hold: %s' % all(ic.values()))
    results['R=%s' % R] = {('dt(l) > 0' if kk == 1 else 'dt(l) < 0'): vv[1] for kk, vv in gate[str(R)].items()}

# comparisons across the two events (paper: "the logarithmic curvature gradients differ by -9e^3")
q1, q2 = gate['1'][1][0], gate['2'][1][0]
diff = [clean(q2['dlog'][x] - q1['dlog'][x]) for x in ('D', 'Delta', 'E', 'N')]
cross = {}
lines_out.append('Comparisons between the two events (tetrad with dr(l) < 0, dt(l) > 0):')
cross['gradient difference -9 e^3 (components on l, n, E, N)'] = compare(
    '  dlog Psi2 (R=2) - (R=1) on (l, n, E, N)', sp.Matrix(diff).T, sp.Matrix([[0, 0, 0, -9]]),
    PRINTED_LINES['gradient difference -9 e^3'])
# paper: "the conformal change keeps rho and mu and shifts tau and pi by the components of df along m and mbar,
# which maps the values tau=pi=(1-iR^2)/sqrt2 at R=1 to those at R=2", with df = 3e^3.
# Derivation used: for g~ = e^{2f} g with l~ = e^{-f} l, n~ = e^{-f} n, m~ = e^{-f} m and f = 0 at the event,
# nabla~_X Y = nabla_X Y + X(f) Y + Y(f) X - g(X,Y) grad f gives tau~ = tau - delta f, pi~ = pi + deltabar f,
# rho~ = rho - D f, mu~ = mu + Delta f, Psi2~ = Psi2 (the event value).
mvec = {'E': S.One / sqrt(2), 'N': I / sqrt(2)}
df = {'D': 0, 'Delta': 0, 'E': 0, 'N': 3}
delta_f = df['E'] * mvec['E'] + df['N'] * mvec['N']
deltabar_f = df['E'] * mvec['E'] - df['N'] * mvec['N']
cross['df = 3 e^3: tau'] = compare('  tau(R=1) - delta f', q1['tau'] - delta_f, q2['tau'],
                                   PRINTED_LINES['df = 3 e^3 maps tau, pi (R=1) to tau, pi (R=2)'])
cross['df = 3 e^3: pi'] = compare('  pi(R=1) + deltabar f', q1['pi'] + deltabar_f, q2['pi'],
                                  PRINTED_LINES['df = 3 e^3 maps tau, pi (R=1) to tau, pi (R=2)'])
cross['df = 3 e^3: dlog Psi2 shift -3 df'] = compare('  -3 df(N) (weight -3)', -3 * df['N'], diff[3],
                                                     PRINTED_LINES['gradient difference -9 e^3'])
cross['station slope difference -6'] = compare('  N|B|(R=2) - N|B|(R=1)', q2['N_absB'] - q1['N_absB'], -6,
                                               PRINTED_LINES['station slope difference -6'])
# paper: "For |s|<=1/(4C) and t^2<=1/(4C) the remainder is at most |s|/2, hence |D(s,t)|>=11/2|s|"
cross['bound 11/2'] = compare('  |N|B| difference| - 1/2', sp.Abs(q2['N_absB'] - q1['N_absB']) - S.Half,
                              Rational(11, 2), PRINTED_LINES['bound 11/2'])
cross['S = tau + pibar agrees'] = compare('  S(R=2) - S(R=1)', q2['S_bracket'] - q1['S_bracket'], 0,
                                          PRINTED_LINES['S = tau + pibar agrees at R = 1, 2'])
# printed numbers of the families at opening t that are pure algebra of the printed data
tt = sp.Symbol('t', positive=True)
h2, k2 = tt**2, -tt**2
# paper Eq. (openings): Psi0/Psi2 = -6h^2/(1+h^2k^2), Psi4/Psi2 = -6k^2/(1+h^2k^2)
cross['extreme ratios'] = compare('  (Psi0/Psi2, Psi4/Psi2) from h^2 = t^2, k^2 = -t^2',
                                  sp.Matrix([[-6 * h2 / (1 + h2 * k2), -6 * k2 / (1 + h2 * k2)]]),
                                  sp.Matrix([[-6 * tt**2 / (1 - tt**4), 6 * tt**2 / (1 - tt**4)]]),
                                  PRINTED_LINES['extreme ratios -6t^2/(1-t^4), 6t^2/(1-t^4)'])
aa, cc = 2 * tt / (1 + tt**2), (1 - tt**2) / (1 + tt**2)
rays = [sp.Matrix([1, cc, aa, 0]), sp.Matrix([1, cc, -aa, 0]), sp.Matrix([1, -cc, 0, aa]), sp.Matrix([1, -cc, 0, -aa])]
cross['expansion differences'] = compare('  df(r) = 3 e^3(r) on (r+, r-, p+, p-)', sp.Matrix([[3 * v[3] for v in rays]]),
                                         sp.Matrix([[0, 0, 3 * aa, -3 * aa]]),
                                         PRINTED_LINES['expansion differences (0,0,3a,-3a)'])
# 0 < t < 1: compare the squares (the magnitude is the square root of both)
cross['direction determinant'] = compare('  det(r+, r-, p+, p-)^2 vs (8ca^2)^2', sp.factor(sp.Matrix.hstack(*rays).det()**2),
                                         (8 * cc * aa**2)**2, PRINTED_LINES['direction determinant magnitude 8ca^2'])
results['comparisons'] = cross

# ------------------------------------------------------------------ sign classes (informative, not gated)
classes = {}
pv_keys = ['rho', 'mu', 'tau', 'pi', 'N|B|', 'N log|Psi2|', 'N arg Psi2', 'Dw', 'Delta w', 'Nw', 'K']
for R in (S(1), S(2)):
    for ldir, tor, chart in itertools.product((-1, 1), (1, -1), (1, -1)):
        q = event_quantities(R, R**4, R**2 / 4 + R**6, ldir, tor, chart)
        assert q['dr_l'] == ldir and q['dt_l'] == tor
        rd = readings(q)
        pv = printed_values(R)
        vals = {'rho': q['rho'], 'mu': q['mu'], 'tau': q['tau'], 'pi': q['pi'], 'N|B|': q['N_absB'],
                'N log|Psi2|': rd['N_log_absPsi2'], 'N arg Psi2': rd['N_arg_Psi2'], 'Dw': q['Dw'],
                'Delta w': q['Deltaw'], 'Nw': q['Nw'], 'K': rd['K_frame']}
        pr = {'rho': pv['rho'], 'mu': pv['mu'], 'tau': pv['tau'], 'pi': pv['pi'], 'N|B|': pv['N|B|'],
              'N log|Psi2|': pv['N log|Psi2| (magnitude slope)'], 'N arg Psi2': pv['N arg Psi2 (phase slope)'],
              'Dw': pv['Dw'], 'Delta w': pv['Delta w'], 'Nw': pv['Nw'], 'K': pv['K (mass reading 5, 65)']}
        key = 'R=%s dr(l)%s0 dt(l)%s0 chart %s' % (R, '<' if ldir == -1 else '>', '>' if tor == 1 else '<',
                                                  'dt^ds^dr^dp' if chart == 1 else 'dt^ds^dp^dr')
        classes[key] = {'values': {kk: sp.sstr(vv) for kk, vv in vals.items()},
                        'all_printed_reproduced': all(exact_equal(vals[kk], pr[kk]) for kk in pv_keys),
                        'differs_from_print': [kk for kk in pv_keys if not exact_equal(vals[kk], pr[kk])]}
results['sign_classes'] = classes
lines_out.append('Tetrad classes reproducing every printed sign: %s'
                 % [kk for kk, vv in classes.items() if vv['all_printed_reproduced']])

# ------------------------------------------------------------------ the other order of the two constants
other = {}
for R in (S(1), S(2)):
    k, eps = R**2 / 4 + R**6, R**4
    g, P, Q, Om, Sig = metric(R, k, eps)
    rz = ricci_identically_zero(R, k, eps)
    best = None
    rows = {}
    for ldir, tor, chart in itertools.product((-1, 1), (1, -1), (1, -1)):
        q = event_quantities(R, k, eps, ldir, tor, chart)
        rd = readings(q)
        pv = printed_values(R)
        okc = all(exact_equal(a_, b_) for a_, b_ in (
            (q['rho'], pv['rho']), (q['mu'], pv['mu']), (q['tau'], pv['tau']), (q['pi'], pv['pi']),
            (q['absB'], pv['absB (B=2E)']), (q['N_absB'], pv['N|B|']), (q['Nw'], pv['Nw']),
            (rd['K_intrinsic'], pv['K (mass reading 5, 65)'])))
        rows['dr(l) %+d dt(l) %+d chart %+d' % (ldir, tor, chart)] = {
            'reproduces the printed set': okc,
            'rho': sp.sstr(q['rho']), 'mu': sp.sstr(q['mu']), 'tau': sp.sstr(q['tau']), 'pi': sp.sstr(q['pi']),
            'N|B|': sp.sstr(q['N_absB']), 'N log Psi2': sp.sstr(q['dlog']['N'])}
        best = (q, rd)
    q, rd = best
    other['R=%s' % R] = {'(k, eps)': [sp.sstr(k), sp.sstr(eps)], 'Ricci identically zero': rz,
                         'Q(R)': sp.sstr(q['Q_at_event']), 'P(0)': sp.sstr(q['P_at_event']),
                         'Psi2': sp.sstr(q['Psi2']), 'rho*mu': sp.sstr(clean(q['rho'] * q['mu'])),
                         '|B|': sp.sstr(q['absB']), '|tau|^2': sp.sstr(clean(sp.Abs(q['tau'])**2)),
                         'K (tetrad-free, Eq. mass)': sp.sstr(rd['K_intrinsic']), 'classes': rows}
    lines_out.append('Other order (k, eps) = (%s, %s) at R = %s: Ricci zero %s, Q(R) = %s, Psi2 = %s, rho*mu = %s, '
                     '|B| = %s, K = %s' % (k, eps, R, rz, q['Q_at_event'], q['Psi2'], clean(q['rho'] * q['mu']),
                                          q['absB'], rd['K_intrinsic']))
results['other_order_of_constants'] = other

verdict = 'AGREES' if ok_all else 'DIFFERS'
for ln in lines_out:
    print(ln)
print('conventions:', json.dumps(report['conventions'], indent=1))
print(verdict)
print('python', sys.version)
print('sympy', sp.__version__)
print('run time %.1f s' % (time.time() - T0))
out = {'verdict': verdict, 'mutate': MUTATE, 'conventions': report['conventions'], 'ricci_identically_zero': ricci,
       'results': results, 'python': sys.version, 'sympy': sp.__version__,
       'run_time_seconds': round(time.time() - T0, 1)}
here = os.path.dirname(os.path.abspath(__file__))
fn = os.path.join(here, 'accelerating_witnesses.json') if MUTATE is None else \
    os.path.join(os.getcwd(), 'accelerating_witnesses-MUTATE-%s.json' % MUTATE)
with open(fn, 'w', encoding='utf-8') as fh:
    json.dump(out, fh, indent=1, sort_keys=True, default=str)
    fh.write('\n')
sys.exit(0 if ok_all else 1)
