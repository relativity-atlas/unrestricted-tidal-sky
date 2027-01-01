"""The normal rate of the wave trace on the static strict type-I seed: delta N(Box e) = (1040/1029) alpha.

Paper, appendix "Realizing the six curvature variations in vacuum", subsection "A wave reading one
derivative later". From the static vacuum seed and the frame the paper states, the script computes the
Weyl scalars q = Psi_2, e = Psi_0 = Psi_4, the covector b = (lambda, -sigma, nu, -kappa) and zeta = e/q,
then evaluates the paper's formula for delta_* nabla_a(Box e) contracted with N, for the stated half-curl
f (f_01 = f_23 = alpha, all other independent components zero) at r = 1. Exact arithmetic throughout.
"""
import json
import os
import sys

import sympy
from sympy import I, Matrix, Rational, S, diff, simplify, sqrt, symbols

# ------------------------------------------------------------------ Newman-Penrose toolkit
# Signature (+---), null tetrad l.n = 1, m.mbar = -1 (paper: "Use signature (+---), with null tetrad
# l.n=1, m.mbar=-1"). Riemann R^a_{bcd} = d_c G^a_{db} - d_d G^a_{cb} + G^a_{ce} G^e_{db} - G^a_{de} G^e_{cb}.
# Weyl scalars Psi_0..Psi_4 = s * C(l,m,l,m), C(l,n,l,m), C(l,m,mbar,n), C(l,n,mbar,n), C(n,mbar,n,mbar);
# the overall sign s is fixed as the paper fixes it: "the Weyl sign by $\Psi_2=-M/r^3$ in Schwarzschild".


def christoffel(g, X):
    n = len(X)
    gi = simplify(g.inv())
    G = [[[S.Zero] * n for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            for c in range(b, n):
                v = sum(gi[a, d] * (diff(g[d, b], X[c]) + diff(g[d, c], X[b]) - diff(g[b, c], X[d]))
                        for d in range(n)) / 2
                v = simplify(v)
                G[a][b][c] = v
                G[a][c][b] = v
    return G


def riemann_low(g, X, G):
    n = len(X)
    Rup = {}
    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in range(c + 1, n):
                    v = diff(G[a][d][b], X[c]) - diff(G[a][c][b], X[d])
                    v += sum(G[a][c][e] * G[e][d][b] - G[a][d][e] * G[e][c][b] for e in range(n))
                    Rup[(a, b, c, d)] = v
    R = {}
    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in range(c + 1, n):
                    R[(a, b, c, d)] = simplify(sum(g[a, e] * Rup[(e, b, c, d)] for e in range(n)))
    return R


def comp(R, a, b, c, d):
    if c == d:
        return S.Zero
    if c < d:
        return R[(a, b, c, d)]
    return -R[(a, b, d, c)]


def weyl_low(g, R, n):
    Ric = Matrix(n, n, lambda b, d: sum(sum(simplify(g.inv())[a, e] * comp(R, e, b, a, d) for e in range(n))
                                          for a in range(n)))
    gi = simplify(g.inv())
    Rs = simplify(sum(gi[b, d] * Ric[b, d] for b in range(n) for d in range(n)))
    C = {}
    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in range(c + 1, n):
                    v = comp(R, a, b, c, d)
                    v -= (g[a, c] * Ric[b, d] - g[a, d] * Ric[b, c] - g[b, c] * Ric[a, d] + g[b, d] * Ric[a, c]) / 2
                    v += Rs * (g[a, c] * g[b, d] - g[a, d] * g[b, c]) / 6
                    C[(a, b, c, d)] = simplify(v)
    return C, Ric


def contract4(C, A, B, Cv, D, n):
    tot = S.Zero
    for a in range(n):
        for b in range(n):
            if A[a] * B[b] == 0:
                continue
            for c in range(n):
                for d in range(n):
                    if c == d:
                        continue
                    tot += comp(C, a, b, c, d) * A[a] * B[b] * Cv[c] * D[d]
    return tot


def lower(g, V, n):
    return [sum(g[a, b] * V[b] for b in range(n)) for a in range(n)]


def nabla_low(g, X, G, V, n):
    """returns N[a][b] = nabla_b V_a for the vector V (components up)."""
    Vl = lower(g, V, n)
    return [[diff(Vl[a], X[b]) - sum(G[c][a][b] * Vl[c] for c in range(n)) for b in range(n)] for a in range(n)]


def bil(N, A, B, n):
    """A^a B^b nabla_b V_a."""
    return sum(N[a][b] * A[a] * B[b] for a in range(n) for b in range(n))


def np_quantities(g, X, l, nv, e2, e3):
    n = len(X)
    m = [(e2[i] + I * e3[i]) / sqrt(2) for i in range(n)]
    mb = [(e2[i] - I * e3[i]) / sqrt(2) for i in range(n)]
    # normalization checks
    def dot(A, B):
        return simplify(sum(g[a, b] * A[a] * B[b] for a in range(n) for b in range(n)))
    assert dot(l, l) == 0 and dot(nv, nv) == 0 and dot(l, nv) == 1
    assert dot(m, m) == 0 and dot(m, mb) == -1 and dot(l, m) == 0 and dot(nv, m) == 0
    G = christoffel(g, X)
    R = riemann_low(g, X, G)
    C, Ric = weyl_low(g, R, n)
    Nl, Nn, Nm = nabla_low(g, X, G, l, n), nabla_low(g, X, G, nv, n), nabla_low(g, X, G, m, n)
    sc = {
        'kappa': bil(Nl, m, l, n), 'sigma': bil(Nl, m, m, n), 'rho': bil(Nl, m, mb, n), 'tau': bil(Nl, m, nv, n),
        'nu': -bil(Nn, mb, nv, n), 'lam': -bil(Nn, mb, mb, n), 'mu': -bil(Nn, mb, m, n), 'pi': -bil(Nn, mb, l, n),
        'eps': (bil(Nl, nv, l, n) - bil(Nm, mb, l, n)) / 2, 'gam': (bil(Nl, nv, nv, n) - bil(Nm, mb, nv, n)) / 2,
        'beta': (bil(Nl, nv, m, n) - bil(Nm, mb, m, n)) / 2, 'alpha': (bil(Nl, nv, mb, n) - bil(Nm, mb, mb, n)) / 2,
    }
    sc = {k: simplify(v) for k, v in sc.items()}
    W = [contract4(C, l, m, l, m, n), contract4(C, l, nv, l, m, n), contract4(C, l, m, mb, nv, n),
         contract4(C, l, nv, mb, nv, n), contract4(C, nv, mb, nv, mb, n)]
    W = [simplify(x) for x in W]
    return sc, W, Ric, m, mb


def weyl_sign():
    """s such that Psi_2 = s C(l,m,mbar,n) equals -M/r^3 for Schwarzschild (Kinnersley tetrad)."""
    t, rr, th, ph, Mm = symbols('t r theta phi M', positive=True)
    f = 1 - 2 * Mm / rr
    g = sympy.diag(f, -1 / f, -rr**2, -rr**2 * sympy.sin(th)**2)
    l = [1 / f, S.One, S.Zero, S.Zero]
    nv = [S.Half, -f / 2, S.Zero, S.Zero]
    e2 = [S.Zero, S.Zero, 1 / rr, S.Zero]
    e3 = [S.Zero, S.Zero, S.Zero, 1 / (rr * sympy.sin(th))]
    sc, W, Ric, m, mb = np_quantities(g, [t, rr, th, ph], l, nv, e2, e3)
    assert simplify(sc['rho'] + 1 / rr) == S.Zero  # Kinnersley rho = -1/r (NP spin-coefficient check)
    s = simplify((-Mm / rr**3) / W[2])
    assert s in (S.One, -S.One)
    return s


# ------------------------------------------------------------------ the seed of the paper
s_w = weyl_sign()
t, r, y, v = symbols('t r y v', positive=True)
X = [t, r, y, v]
# paper: "g=r^{-4/7}\dd t^2-\dd r^2-r^{6/7}\dd y^2-r^{12/7}\dd v^2 ."
g = sympy.diag(r**Rational(-4, 7), -1, -r**Rational(6, 7), -r**Rational(12, 7))
# paper: "Put \(N=r^{2/7}\partial_t\), \(l,n=(N\mathbin{\pm}\partial_r)/\sqrt2\), \(m=(r^{-3/7}\partial_y+i r^{-6/7}\partial_v)/\sqrt2\)."
N = [r**Rational(2, 7), S.Zero, S.Zero, S.Zero]
dr = [S.Zero, S.One, S.Zero, S.Zero]
l = [(N[i] + dr[i]) / sqrt(2) for i in range(4)]
nv = [(N[i] - dr[i]) / sqrt(2) for i in range(4)]
e2 = [S.Zero, S.Zero, r**Rational(-3, 7), S.Zero]
e3 = [S.Zero, S.Zero, S.Zero, r**Rational(-6, 7)]
sc, W, Ric, m, mb = np_quantities(g, X, l, nv, e2, e3)
assert all(simplify(Ric[i, j]) == S.Zero for i in range(4) for j in range(4))  # vacuum
Psi = [simplify(s_w * x) for x in W]
assert Psi[1] == S.Zero and Psi[3] == S.Zero  # transverse frame
assert simplify(Psi[0] - Psi[4]) == S.Zero     # symmetric registration Psi_0 = Psi_4
q, e = Psi[2], Psi[0]
zeta = simplify(e / q)  # paper: "\zeta=\Psi_0/\Psi_2"
dzeta = [simplify(diff(zeta, x)) for x in X]
# paper eq. (b): "b=(\lambda,-\sigma,\nu,-\kappa)_{(l,n,m,\bar m)}" (covector components on l, n, m, mbar)
b_frame = [sc['lam'], -sc['sigma'], sc['nu'], -sc['kappa']]
# frame components of d zeta on (l, n, m, mbar)
basis = [l, nv, m, mb]
dz_frame = [simplify(sum(dzeta[i] * B[i] for i in range(4))) for B in basis]
# paper: "\(q=9/(49r^2),\ e=3/(49r^2),\ b=3\dd r/(14r)\)"  (stated intermediate values)
b_paper = [Rational(3, 14) / r * B[1] for B in basis]  # 3 dr/(14 r) evaluated on l, n, m, mbar
inter_ok = [simplify(q - Rational(9, 49) / r**2) == S.Zero, simplify(e - Rational(3, 49) / r**2) == S.Zero]
inter_ok += [simplify(b_frame[k] - b_paper[k]) == S.Zero for k in range(4)]

# ------------------------------------------------------------------ the rate
# paper eq. (germ-wave): "\delta_\ast[\nabla_a(\Box e)]=\frac{q(\zeta^2-9)}{3\zeta} f_{ac}[(\zeta^2-3)b-\dd\zeta]^c"
# paper: "At \(r=1\) choose \(f_{01}=f_{23}=\alpha\) with all other independent components zero"
#        (frame order (l,n,m,mbar)); f is a two-form.
# choice: delta_* N(Box e) = N^a delta_*[nabla_a(Box e)] with N held fixed (N is the unit normal of the frame).
alpha = symbols('alpha', real=True)
f = Matrix(4, 4, lambda a, c: S.Zero)
f[0, 1], f[1, 0] = alpha, -alpha
f[2, 3], f[3, 2] = alpha, -alpha
Ylow = [(zeta**2 - 3) * b_frame[k] - dz_frame[k] for k in range(4)]
# raise the frame index with eta (l.n = 1, m.mbar = -1): Y^l = Y_n, Y^n = Y_l, Y^m = -Y_mbar, Y^mbar = -Y_m
Yup = [Ylow[1], Ylow[0], -Ylow[3], -Ylow[2]]
Nup = [1 / sqrt(2), 1 / sqrt(2), S.Zero, S.Zero]  # N = (l + n)/sqrt(2)
rate = q * (zeta**2 - 9) / (3 * zeta) * sum(Nup[a] * f[a, c] * Yup[c] for a in range(4) for c in range(4))
rate1 = simplify(rate.subs(r, 1))
# paper: "\delta_\ast N(\Box e)=\frac{1040}{1029}\alpha"
manuscript = Rational(1040, 1029) * alpha
ok = simplify(rate1 - manuscript) == S.Zero and all(inter_ok)
verdict = 'AGREES' if ok else 'DIFFERS'
computed = {'delta_N_Box_e_at_r1': str(rate1), 'q': str(q), 'e': str(e), 'zeta': str(zeta),
            'b_on_l_n_m_mbar': [str(simplify(x)) for x in b_frame], 'weyl_sign_s': str(s_w),
            'stated_intermediates_match': [bool(x) for x in inter_ok]}
paper = {'delta_N_Box_e': str(manuscript), 'q': '9/(49 r^2)', 'e': '3/(49 r^2)', 'b': '3 dr/(14 r)'}
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(paper, sort_keys=True))
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'wave_rate.json'), 'w', encoding='utf-8') as fh:
    json.dump({'computed': computed, 'manuscript': paper, 'verdict': verdict,
               'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
