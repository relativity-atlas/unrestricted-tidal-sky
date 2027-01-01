r"""The normal rate of the central wave trace on the static strict type-I seed: delta N(Box q) = (80/343) alpha.

Paper 'The Unrestricted Tidal Sky', appendix "Realizing the six curvature variations in vacuum", subsection
"A wave reading one derivative later":
  "Let \(\Box=\nabla^a\nabla_a\) act on the actual scalar \(e\) in the registered symmetric frame. Its value is
   fixed when the Hessian is fixed. To differentiate it, use the two scalar vacuum wave identities. The part of
   \(\Box e\) that contains \(b\) is q(zeta^2-9)/(3 zeta) [(zeta^2-3) b.b - 2 b.d zeta]. The rest depends only on
   \(q,\zeta\) and their gradients. Differentiating once and using the preceding formula for
   \(\delta_\ast\nabla b\) gives [...] Equation (germ-wave) and the corresponding central scalar wave give
   \delta_\ast N(\Box e)=\frac{1040}{1029}\alpha,\qquad \delta_\ast N(\Box q)=\frac{80}{343}\alpha ."
The paper prints the b-dependent part of Box q (section "Realizing the six curvature variations in vacuum",
subsection "A wave reading one derivative later") and refers to "the corresponding central scalar wave". This script
derives both scalar wave identities from the vacuum Newman-Penrose Bianchi and Ricci identities in the registered
symmetric transverse frame (Psi_1 = Psi_3 = 0, Psi_0 = Psi_4 = e, Psi_2 = q), so that Box q and Box e become
functions of the first curvature jet (q, e, their frame derivatives and b = (lambda, -sigma, nu, -kappa)).
Checks: (i) the NP identities used are verified on a generic (boosted and null-rotated) tetrad of the seed;
(ii) on the seed the derived spin coefficients and both derived wave traces equal the directly computed ones;
(iii) the b-dependent part of the derived Box e equals the printed one; (iv) the derived rate of Box e reproduces
the printed 1040/1029. Then delta_* N(Box q) is computed with the paper's variation
"\delta_\ast(\nabla_a b_c)=\tfrac12 f_{ac}" (so delta_* nabla_a bbar_c = (1/2) conj(f)_{ac}) and compared with 80/343.
Option --mutate: a must-fail control that contracts f in the transposed slot (f_{ca} in place of f_{ac}).
Exact arithmetic throughout.
"""
import json
import os
import sys

import sympy
from sympy import I, Matrix, Rational, S, diff, expand, simplify, sqrt, symbols

MUTATE = '--mutate' in sys.argv[1:]

# ------------------------------------------------------------------ Newman-Penrose toolkit
# paper: "Use signature (+---), with null tetrad l.n=1, m.mbar=-1"; Riemann R^a_{bcd} = d_c G^a_{db} - d_d G^a_{cb}
# + G^a_{ce} G^e_{db} - G^a_{de} G^e_{cb}; the Weyl sign is fixed by "\Psi_2=-M/r^3" in Schwarzschild.


def christoffel(g, X):
    n = len(X)
    gi = simplify(g.inv())
    G = [[[S.Zero] * n for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            for c in range(b, n):
                v = simplify(sum(gi[a, d] * (diff(g[d, b], X[c]) + diff(g[d, c], X[b]) - diff(g[b, c], X[d]))
                                 for d in range(n)) / 2)
                G[a][b][c] = v
                G[a][c][b] = v
    return G


def weyl_low(g, X, G):
    n = len(X)
    gi = simplify(g.inv())
    Rup = {}
    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in range(n):
                    v = diff(G[a][d][b], X[c]) - diff(G[a][c][b], X[d])
                    v += sum(G[a][c][k] * G[k][d][b] - G[a][d][k] * G[k][c][b] for k in range(n))
                    Rup[(a, b, c, d)] = v
    R = {(a, b, c, d): simplify(sum(g[a, k] * Rup[(k, b, c, d)] for k in range(n)))
         for a in range(n) for b in range(n) for c in range(n) for d in range(n)}
    Ric = Matrix(n, n, lambda b, d: simplify(sum(gi[a, k] * R[(k, b, a, d)] for a in range(n) for k in range(n))))
    Rs = simplify(sum(gi[b, d] * Ric[b, d] for b in range(n) for d in range(n)))
    C = {}
    for (a, b, c, d), v in R.items():
        v = v - (g[a, c] * Ric[b, d] - g[a, d] * Ric[b, c] - g[b, c] * Ric[a, d] + g[b, d] * Ric[a, c]) / 2
        v = v + Rs * (g[a, c] * g[b, d] - g[a, d] * g[b, c]) / 6
        C[(a, b, c, d)] = simplify(v)
    return C, Ric


def c4(C, A, B, Cc, D, n=4):
    return sum(C[(a, b, c, d)] * A[a] * B[b] * Cc[c] * D[d]
               for a in range(n) for b in range(n) for c in range(n) for d in range(n)
               if A[a] != 0 and B[b] != 0 and Cc[c] != 0 and D[d] != 0)


def np_all(g, X, G, C, l, nv, m, mb, s_w):
    """Spin coefficients (NP definitions) and Weyl scalars Psi_0..Psi_4 (no simplification)."""
    n = len(X)

    def nab(V):
        Vl = [sum(g[a, b] * V[b] for b in range(n)) for a in range(n)]
        return [[diff(Vl[a], X[b]) - sum(G[c][a][b] * Vl[c] for c in range(n)) for b in range(n)] for a in range(n)]

    def bil(N, A, B):
        return sum(N[a][b] * A[a] * B[b] for a in range(n) for b in range(n))
    Nl, Nn, Nm = nab(l), nab(nv), nab(m)
    sc = {
        'kap': bil(Nl, m, l), 'sig': bil(Nl, m, m), 'rho': bil(Nl, m, mb), 'tau': bil(Nl, m, nv),
        'nu': -bil(Nn, mb, nv), 'lam': -bil(Nn, mb, mb), 'mu': -bil(Nn, mb, m), 'pi': -bil(Nn, mb, l),
        'eps': (bil(Nl, nv, l) - bil(Nm, mb, l)) / 2, 'gam': (bil(Nl, nv, nv) - bil(Nm, mb, nv)) / 2,
        'bet': (bil(Nl, nv, m) - bil(Nm, mb, m)) / 2, 'alp': (bil(Nl, nv, mb) - bil(Nm, mb, mb)) / 2,
    }
    Psi = [s_w * c4(C, l, m, l, m), s_w * c4(C, l, nv, l, m), s_w * c4(C, l, m, mb, nv),
           s_w * c4(C, l, nv, mb, nv), s_w * c4(C, nv, mb, nv, mb)]
    return sc, Psi


def weyl_sign():
    """s such that Psi_2 = s C(l,m,mbar,n) equals -M/r^3 in Schwarzschild (Kinnersley tetrad)."""
    t, rr, th, ph, Mm = symbols('t r theta phi M', positive=True)
    f = 1 - 2 * Mm / rr
    g = sympy.diag(f, -1 / f, -rr**2, -rr**2 * sympy.sin(th)**2)
    X = [t, rr, th, ph]
    G = christoffel(g, X)
    C, _ = weyl_low(g, X, G)
    l = [1 / f, S.One, S.Zero, S.Zero]
    nv = [S.Half, -f / 2, S.Zero, S.Zero]
    m = [S.Zero, S.Zero, 1 / (sqrt(2) * rr), I / (sqrt(2) * rr * sympy.sin(th))]
    mb = [S.Zero, S.Zero, 1 / (sqrt(2) * rr), -I / (sqrt(2) * rr * sympy.sin(th))]
    sc, Psi = np_all(g, X, G, C, l, nv, m, mb, 1)
    assert simplify(sc['rho'] + 1 / rr) == 0
    s = simplify((-Mm / rr**3) / Psi[2])
    assert s in (S.One, -S.One)
    return s


s_w = weyl_sign()

# ------------------------------------------------------------------ the seed of the paper
t, r, y, v = symbols('t r y v', positive=True)
X = [t, r, y, v]
# paper: "g=r^{-4/7}\dd t^2-\dd r^2-r^{6/7}\dd y^2-r^{12/7}\dd v^2 ."
g = sympy.diag(r**Rational(-4, 7), -1, -r**Rational(6, 7), -r**Rational(12, 7))
Gs = christoffel(g, X)
Cs, Rics = weyl_low(g, X, Gs)
assert all(simplify(Rics[i, j]) == 0 for i in range(4) for j in range(4))   # vacuum
# paper: "Put \(N=r^{2/7}\partial_t\), \(l,n=(N\mathbin{\pm}\partial_r)/\sqrt2\),
#         \(m=(r^{-3/7}\partial_y+i r^{-6/7}\partial_v)/\sqrt2\)."
Nv = [r**Rational(2, 7), S.Zero, S.Zero, S.Zero]
l0 = [(Nv[i] + (1 if i == 1 else 0)) / sqrt(2) for i in range(4)]
n0 = [(Nv[i] - (1 if i == 1 else 0)) / sqrt(2) for i in range(4)]
m0 = [S.Zero, S.Zero, r**Rational(-3, 7) / sqrt(2), I * r**Rational(-6, 7) / sqrt(2)]
mb0 = [S.Zero, S.Zero, r**Rational(-3, 7) / sqrt(2), -I * r**Rational(-6, 7) / sqrt(2)]


def dirder(V, F):
    return sum(V[i] * diff(F, X[i]) for i in range(4))


# ------------------------------------------------------------------ (i) the NP identities, on a generic tetrad
# Vacuum Bianchi identities (Newman-Penrose 1962), all Psi_k kept:
def bianchi(sc, P, d):
    k, sg, rh, ta, nu, la, mu, pi, ep, ga, be, al = [sc[x] for x in
                                                    ('kap', 'sig', 'rho', 'tau', 'nu', 'lam', 'mu', 'pi', 'eps', 'gam', 'bet', 'alp')]
    D, De, dl, dlb = d
    return [
        dlb(P[0]) - D(P[1]) - ((4 * al - pi) * P[0] - 2 * (2 * rh + ep) * P[1] + 3 * k * P[2]),
        De(P[0]) - dl(P[1]) - ((4 * ga - mu) * P[0] - 2 * (2 * ta + be) * P[1] + 3 * sg * P[2]),
        dlb(P[1]) - D(P[2]) - (la * P[0] + 2 * (al - pi) * P[1] - 3 * rh * P[2] + 2 * k * P[3]),
        De(P[1]) - dl(P[2]) - (nu * P[0] + 2 * (ga - mu) * P[1] - 3 * ta * P[2] + 2 * sg * P[3]),
        dlb(P[2]) - D(P[3]) - (2 * la * P[1] - 3 * pi * P[2] + 2 * (ep - rh) * P[3] + k * P[4]),
        De(P[2]) - dl(P[3]) - (2 * nu * P[1] - 3 * mu * P[2] + 2 * (be - ta) * P[3] + sg * P[4]),
        dlb(P[3]) - D(P[4]) - (3 * la * P[2] - 2 * (al + 2 * pi) * P[3] + (4 * ep - rh) * P[4]),
        De(P[3]) - dl(P[4]) - (3 * nu * P[2] - 2 * (ga + 2 * mu) * P[3] + (4 * be - ta) * P[4]),
    ]


def ricci_rhs(c, P):
    """Right sides of the six vacuum NP Ricci identities used below (Newman-Penrose 1962, Phi = Lambda = 0);
    c maps names to values, a trailing 'b' marks the complex conjugate."""
    return {
        'Dsig-dkap': (c['rho'] + c['rhob']) * c['sig'] + (3 * c['eps'] - c['epsb']) * c['sig']
        - (c['tau'] - c['pib'] + c['alpb'] + 3 * c['bet']) * c['kap'] + P[0],
        'Dmu-dpi': c['rhob'] * c['mu'] + c['sig'] * c['lam'] + c['pi'] * c['pib'] - (c['eps'] + c['epsb']) * c['mu']
        - c['pi'] * (c['alpb'] - c['bet']) - c['nu'] * c['kap'] + P[2],
        'Dlam_n-dbnu': -(c['mu'] + c['mub']) * c['lam'] - (3 * c['gam'] - c['gamb']) * c['lam']
        + (3 * c['alp'] + c['betb'] + c['pi'] - c['taub']) * c['nu'] - P[4],
        'Drho_n-dbtau': -(c['rho'] * c['mub'] + c['sig'] * c['lam']) + (c['betb'] - c['alp'] - c['taub']) * c['tau']
        + (c['gam'] + c['gamb']) * c['rho'] + c['nu'] * c['kap'] - P[2],
        'Dgam-Deps_n': (c['tau'] + c['pib']) * c['alp'] + (c['taub'] + c['pi']) * c['bet']
        - (c['eps'] + c['epsb']) * c['gam'] - (c['gam'] + c['gamb']) * c['eps'] + c['tau'] * c['pi']
        - c['nu'] * c['kap'] + P[2],
        'dalp-dbbet': c['mu'] * c['rho'] - c['lam'] * c['sig'] + c['alp'] * c['alpb'] + c['bet'] * c['betb']
        - 2 * c['alp'] * c['bet'] + c['gam'] * (c['rho'] - c['rhob']) + c['eps'] * (c['mu'] - c['mub']) - P[2],
    }


def ricci_lhs(sc, d):
    D, De, dl, dlb = d
    return {'Dsig-dkap': D(sc['sig']) - dl(sc['kap']), 'Dmu-dpi': D(sc['mu']) - dl(sc['pi']),
            'Dlam_n-dbnu': De(sc['lam']) - dlb(sc['nu']), 'Drho_n-dbtau': De(sc['rho']) - dlb(sc['tau']),
            'Dgam-Deps_n': D(sc['gam']) - De(sc['eps']), 'dalp-dbbet': dl(sc['alp']) - dlb(sc['bet'])}


def conjv(V):
    return [sympy.conjugate(x) for x in V]


# generic tetrad: boost, null rotation about l, null rotation about n (polynomial parameters)
A = 1 + t / 2
cpar = (t + 2 * y) / 3 + I * (v - t) / 5
dpar = (y - v) / 4 + I * t / 3
l1, n1, m1 = [A * x for x in l0], [x / A for x in n0], list(m0)
cb = sympy.conjugate(cpar)
l2 = l1
m2 = [m1[i] + cb * l1[i] for i in range(4)]
n2 = [n1[i] + cpar * m1[i] + cb * conjv(m1)[i] + cpar * cb * l1[i] for i in range(4)]
db = sympy.conjugate(dpar)
n3 = n2
m3 = [m2[i] + dpar * n2[i] for i in range(4)]
l3 = [l2[i] + db * m2[i] + dpar * conjv(m2)[i] + dpar * db * n2[i] for i in range(4)]
mb3 = conjv(m3)
pt = {t: Rational(1, 3), r: 1, y: Rational(1, 2), v: Rational(-1, 4)}


def num(ex):
    return simplify(expand(ex.subs(pt)))


def dot(A_, B_):
    return sum(g[a, b] * A_[a] * B_[b] for a in range(4) for b in range(4))


norm_ok = all(num(x) == val for x, val in [(dot(l3, n3), 1), (dot(m3, mb3), -1), (dot(l3, l3), 0), (dot(n3, n3), 0),
                                            (dot(m3, m3), 0), (dot(l3, m3), 0), (dot(n3, m3), 0)])
scg, Pg = np_all(g, X, Gs, Cs, l3, n3, m3, mb3, s_w)
dg = (lambda F: dirder(l3, F), lambda F: dirder(n3, F), lambda F: dirder(m3, F), lambda F: dirder(mb3, F))
bianchi_generic = [num(x) == 0 for x in bianchi(scg, Pg, dg)]
cg = dict(scg)
cg.update({k + 'b': sympy.conjugate(val) for k, val in scg.items()})
rl, rr_ = ricci_lhs(scg, dg), ricci_rhs(cg, Pg)
ricci_generic = {k: num(rl[k] - rr_[k]) == 0 for k in rl}
generic_nonzero = {k: num(val) != 0 for k, val in scg.items()}

# ------------------------------------------------------------------ the two scalar vacuum wave identities
# First curvature jet as independent symbols: q, e; frame derivatives X_l = D X, X_n = Delta X, X_m = delta X,
# X_mb = deltabar X; b = (lambda, -sigma, nu, -kappa) on (l, n, m, mbar); conjugates carry a trailing b.
names = ['q', 'e', 'q_l', 'q_n', 'q_m', 'q_mb', 'e_l', 'e_n', 'e_m', 'e_mb', 'lam', 'sig', 'nu', 'kap']
J = {k: symbols(k) for k in names}
Jb = {k: symbols(k + 'b') for k in names}
cmap = {I: -I}
for k in names:
    kb = k
    if k.endswith('_m'):
        kb = k[:-2] + '_mb'
    elif k.endswith('_mb'):
        kb = k[:-3] + '_m'
    cmap[J[k]] = Jb[kb]
    cmap[Jb[kb]] = J[k]


def cj(ex):
    return ex.xreplace(cmap)


q, e = J['q'], J['e']
la, sg, nu, ka = J['lam'], J['sig'], J['nu'], J['kap']
# registered symmetric transverse frame: Psi_1 = Psi_3 = 0, Psi_0 = Psi_4 = e, Psi_2 = q. Solving the eight
# Bianchi rows (with Psi_1 = Psi_3 = 0) for the eight remaining spin coefficients:
sc = {}
sc['lam'], sc['sig'], sc['nu'], sc['kap'] = la, sg, nu, ka
sc['rho'] = (J['q_l'] + la * e) / (3 * q)               # D q = 3 rho q - lambda e
sc['tau'] = (J['q_m'] + nu * e) / (3 * q)               # delta q = 3 tau q - nu e
sc['pi'] = (ka * e - J['q_mb']) / (3 * q)               # deltabar q = -3 pi q + kappa e
sc['mu'] = (sg * e - J['q_n']) / (3 * q)                # Delta q = -3 mu q + sigma e
sc['alp'] = (J['e_mb'] + sc['pi'] * e - 3 * ka * q) / (4 * e)   # (deltabar + pi - 4 alpha) e = 3 q kappa
sc['gam'] = (J['e_n'] + sc['mu'] * e - 3 * sg * q) / (4 * e)    # (Delta + mu - 4 gamma) e = 3 q sigma
sc['eps'] = (-J['e_l'] - 3 * la * q + sc['rho'] * e) / (4 * e)  # (D + 4 eps - rho) e = -3 q lambda
sc['bet'] = (-J['e_m'] - 3 * nu * q + sc['tau'] * e) / (4 * e)  # (delta + 4 beta - tau) e = -3 q nu
c = dict(sc)
c.update({k + 'b': cj(val) for k, val in sc.items()})
Pj = [e, S.Zero, q, S.Zero, e]
RR = ricci_rhs(c, Pj)
# frame derivatives of q and e in terms of the jet (the eight Bianchi rows)
dq = {'l': J['q_l'], 'n': J['q_n'], 'm': J['q_m'], 'mb': J['q_mb']}
de = {'l': J['e_l'], 'n': J['e_n'], 'm': J['e_m'], 'mb': J['e_mb']}
# Box f = D Delta f + Delta D f - delta deltabar f - deltabar delta f + (eps+epsb-rho-rhob) Delta f
#         + (mu+mub-gam-gamb) D f - (pib-tau+bet-alpb) deltabar f - (pi-taub+betb-alp) delta f
# (divergences of the tetrad legs from the NP definitions). The second derivatives are expanded with the Bianchi
# rows; derivatives of spin coefficients occur only in the six Ricci combinations above.
cc = c
div = (cc['eps'] + cc['epsb'] - cc['rho'] - cc['rhob']), (cc['mu'] + cc['mub'] - cc['gam'] - cc['gamb']), \
      (cc['pib'] - cc['tau'] + cc['bet'] - cc['alpb']), (cc['pi'] - cc['taub'] + cc['betb'] - cc['alp'])


def first_order_div(dd):
    return div[0] * dd['n'] + div[1] * dd['l'] - div[2] * dd['mb'] - div[3] * dd['m']


# Box q: D(-3 mu q + sigma e) + Delta(3 rho q - lambda e) - delta(-3 pi q + kappa e) - deltabar(3 tau q - nu e)
box_q = (-3 * q * RR['Dmu-dpi'] + 3 * q * RR['Drho_n-dbtau'] + e * RR['Dsig-dkap'] - e * RR['Dlam_n-dbnu']
         - 3 * cc['mu'] * dq['l'] + sg * de['l'] + 3 * cc['rho'] * dq['n'] - la * de['n']
         + 3 * cc['pi'] * dq['m'] - ka * de['m'] - 3 * cc['tau'] * dq['mb'] + nu * de['mb']
         + first_order_div(dq))
# Box e: D((4 gam - mu) e + 3 sigma q) + Delta(-3 lambda q - (4 eps - rho) e)
#        - delta((4 alp - pi) e + 3 kappa q) - deltabar(-3 nu q - (4 bet - tau) e)
box_e = (4 * e * RR['Dgam-Deps_n'] - e * RR['Dmu-dpi'] + e * RR['Drho_n-dbtau'] - 4 * e * RR['dalp-dbbet']
         + 3 * q * RR['Dsig-dkap'] - 3 * q * RR['Dlam_n-dbnu']
         + (4 * cc['gam'] - cc['mu']) * de['l'] + 3 * sg * dq['l']
         - 3 * la * dq['n'] - (4 * cc['eps'] - cc['rho']) * de['n']
         - (4 * cc['alp'] - cc['pi']) * de['m'] - 3 * ka * dq['m']
         + 3 * nu * dq['mb'] + (4 * cc['bet'] - cc['tau']) * de['mb']
         + first_order_div(de))
box_q, box_e = expand(box_q), expand(box_e)

# ------------------------------------------------------------------ (ii) the seed values at r = 1
scs, Ps = np_all(g, X, Gs, Cs, l0, n0, m0, mb0, s_w)
q_s, e_s = simplify(Ps[2]), simplify(Ps[0])
assert simplify(Ps[1]) == 0 and simplify(Ps[3]) == 0 and simplify(Ps[0] - Ps[4]) == 0
d0 = {'l': l0, 'n': n0, 'm': m0, 'mb': mb0}
jet_s = {J['q']: q_s, J['e']: e_s}
for k_, V in d0.items():
    jet_s[J['q_' + k_]] = dirder(V, q_s)
    jet_s[J['e_' + k_]] = dirder(V, e_s)
jet_s.update({J['lam']: scs['lam'], J['sig']: scs['sig'], J['nu']: scs['nu'], J['kap']: scs['kap']})
jet_s = {k_: simplify(val) for k_, val in jet_s.items()}
jet_s.update({cj(k_): simplify(sympy.conjugate(val)) for k_, val in list(jet_s.items())})
at1 = {k_: simplify(val.subs(r, 1)) for k_, val in jet_s.items()}
seed_spin_ok = all(simplify(sc[k_].subs(jet_s) - scs[k_]) == 0 for k_ in sc)
gi = g.inv()


def box_direct(F):
    """g^{ab} (d_a d_b F - Gamma^c_{ab} d_c F) on the seed."""
    return simplify(sum(gi[a, b] * (diff(F, X[a], X[b]) - sum(Gs[cc_][a][b] * diff(F, X[cc_]) for cc_ in range(4)))
                        for a in range(4) for b in range(4)))


box_q_seed_ok = simplify(box_q.subs(jet_s) - box_direct(q_s)) == 0
box_e_seed_ok = simplify(box_e.subs(jet_s) - box_direct(e_s)) == 0

# ------------------------------------------------------------------ (iii) the printed b-part of Box e
# paper: "The part of \(\Box e\) that contains \(b\) is q(zeta^2-9)/(3 zeta)[(zeta^2-3) b.b - 2 b.d zeta]"
bsyms = [la, sg, nu, ka, Jb['lam'], Jb['sig'], Jb['nu'], Jb['kap']]
zeta = e / q
dz = {k_: (de[k_] * q - e * dq[k_]) / q**2 for k_ in dq}
b_low = {'l': la, 'n': -sg, 'm': nu, 'mb': -ka}           # paper eq. (b): b = (lambda, -sigma, nu, -kappa)
bb = 2 * b_low['l'] * b_low['n'] - 2 * b_low['m'] * b_low['mb']
bdz = b_low['l'] * dz['n'] + b_low['n'] * dz['l'] - b_low['m'] * dz['mb'] - b_low['mb'] * dz['m']
printed_b_part_e = q * (zeta**2 - 9) / (3 * zeta) * ((zeta**2 - 3) * bb - 2 * bdz)


def b_part(F):
    F0 = F.subs({x: 0 for x in bsyms})
    return expand(F - F0)


b_part_e_ok = simplify(b_part(box_e) - expand(printed_b_part_e)) == 0
b_part_q = sympy.factor(b_part(box_q))
holomorphic_q = all(simplify(diff(box_q, x)) == 0 for x in bsyms[4:])

# ------------------------------------------------------------------ (iv) the rate
# paper: "At \(r=1\) choose \(f_{01}=f_{23}=\alpha\) with all other independent components zero" (frame order
# (l, n, m, mbar)); "\delta_\ast(\nabla_a b_c)=\tfrac12 f_{ac}". b-components on (l,n,m,mbar):
# (lambda, -sigma, nu, -kappa); bbar-components: (lambdab, -sigmab, -kappab, nub); conj(f)_{ac} = conj(f(ebar_a, ebar_c)).
alpha = symbols('alpha', real=True)
f = Matrix(4, 4, lambda a_, c_: S.Zero)
f[0, 1], f[1, 0], f[2, 3], f[3, 2] = alpha, -alpha, alpha, -alpha
swap = [0, 1, 3, 2]
fb = Matrix(4, 4, lambda a_, c_: sympy.conjugate(f[swap[a_], swap[c_]]))
bcomp = [(la, 1), (sg, -1), (nu, 1), (ka, -1)]
bbcomp = [(Jb['lam'], 1), (Jb['sig'], -1), (Jb['kap'], -1), (Jb['nu'], 1)]


def rate(F, a_):
    """delta_* e_a(F) = sum_c dF/d b_c (f_ac/2) + dF/d bbar_c (fbar_ac/2) at the seed, r = 1."""
    tot = S.Zero
    for c_ in range(4):
        fa = f[c_, a_] if MUTATE else f[a_, c_]     # plant: transposed slot
        fba = fb[c_, a_] if MUTATE else fb[a_, c_]
        sym, sgn = bcomp[c_]
        tot += sgn * diff(F, sym) * fa / 2
        sym, sgn = bbcomp[c_]
        tot += sgn * diff(F, sym) * fba / 2
    return simplify(tot.subs(at1))


N_comp = [1 / sqrt(2), 1 / sqrt(2), 0, 0]   # N = (l + n)/sqrt 2
rate_e = simplify(sum(N_comp[a_] * rate(box_e, a_) for a_ in range(2)))
rate_q = simplify(sum(N_comp[a_] * rate(box_q, a_) for a_ in range(2)))
# paper: "\delta_\ast N(\Box e)=\frac{1040}{1029}\alpha,\qquad \delta_\ast N(\Box q)=\frac{80}{343}\alpha ."
printed_e, printed_q = Rational(1040, 1029) * alpha, Rational(80, 343) * alpha
checks = {'generic_tetrad_normalized': bool(norm_ok), 'bianchi_rows_on_generic_tetrad': all(bianchi_generic),
          'ricci_identities_on_generic_tetrad': all(ricci_generic.values()),
          'generic_tetrad_all_spin_coefficients_nonzero': all(generic_nonzero.values()),
          'seed_spin_coefficients_from_jet': bool(seed_spin_ok), 'derived_box_q_equals_seed_box_q': bool(box_q_seed_ok),
          'derived_box_e_equals_seed_box_e': bool(box_e_seed_ok),
          'derived_b_part_of_box_e_equals_print': bool(b_part_e_ok),
          'rate_of_box_e_equals_print_1040_1029': simplify(rate_e - printed_e) == 0}
agree_q = simplify(rate_q - printed_q) == 0
ok = agree_q and all(checks.values())
verdict = 'AGREES' if ok else 'DIFFERS'
computed = {'delta_N_Box_q_at_r1': str(rate_q), 'delta_N_Box_e_at_r1': str(rate_e),
            'b_part_of_Box_q': str(b_part_q), 'b_part_of_Box_q_free_of_bbar': bool(holomorphic_q),
            'seed_q_e_b': [str(q_s), str(e_s), str([simplify(sg_ * scs[k_]) for k_, sg_ in (('lam', 1), ('sig', -1), ('nu', 1), ('kap', -1))])],
            'seed_raw_lambda_sigma_nu_kappa': str([simplify(scs[k_]) for k_ in ('lam', 'sig', 'nu', 'kap')]),
            'weyl_sign_s': str(s_w), 'checks': {k_: bool(val) for k_, val in checks.items()}}
paper = {'delta_N_Box_q': str(printed_q), 'delta_N_Box_e': str(printed_e)}
inputs = {'seed': 'g = r^(-4/7) dt^2 - dr^2 - r^(6/7) dy^2 - r^(12/7) dv^2', 'event': 'r = 1',
          'f': 'f_01 = f_23 = alpha (frame order l, n, m, mbar), others zero', 'mutate': MUTATE}
print('inputs:', json.dumps(inputs, sort_keys=True))
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(paper, sort_keys=True))
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
name = 'central_wave_rate_mutated.json' if MUTATE else 'central_wave_rate.json'
with open(os.path.join(here, name), 'w', encoding='utf-8') as fh:
    json.dump({'inputs': inputs, 'computed': computed, 'manuscript': paper, 'verdict': verdict,
               'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
sys.exit(0 if verdict == 'AGREES' else 1)
