"""The mass reading on the Kasner metric with exponents p = (-2, 3, 6)/7, first-axis branch.

Paper, appendix "Curvature-selected symmetry, strain and the mass--twist relation", subsection "The type-I
divergence, strain and the extended mass--twist relation": on Kasner with p = (-2,3,6)/7 on the first-axis branch,
Psi_2 = -9/(49 t^2), w = k t^(2/3) with k = (49/9)^(1/3), and the reading K = -34 t^(-2/3)/(81 k).
The script computes, from the Kasner metric and the first-axis frame, the Weyl scalars, the spin
coefficients, b, A, zeta and w, and evaluates the paper's type-I reading
K = Re[2/w - w^2 (A - zeta b/3)^2] (eq. covector-reading), and also 2/w - g^{-1}(dw, dw).
Exact arithmetic throughout.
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


# ------------------------------------------------------------------ Kasner, first-axis branch
s_w = weyl_sign()
t, x1, x2, x3 = symbols('t x1 x2 x3', positive=True)
X = [t, x1, x2, x3]
# paper: "take Kasner with $p=(-2,3,6)/7$ on the first-axis branch"
# choice: the Kasner metric in its standard form g = dt^2 - sum_i t^(2 p_i) dx_i^2 (signature +---, as in
# the paper); the first-axis frame puts the real null legs along t and x1:
# l, n = (d_t +- t^(-p1) d_1)/sqrt2, m = (t^(-p2) d_2 + i t^(-p3) d_3)/sqrt2.
p1, p2, p3 = Rational(-2, 7), Rational(3, 7), Rational(6, 7)
assert p1 + p2 + p3 == 1 and p1**2 + p2**2 + p3**2 == 1  # vacuum Kasner exponents
g = sympy.diag(1, -t**(2 * p1), -t**(2 * p2), -t**(2 * p3))
et = [S.One, S.Zero, S.Zero, S.Zero]
e1 = [S.Zero, t**(-p1), S.Zero, S.Zero]
l = [(et[i] + e1[i]) / sqrt(2) for i in range(4)]
nv = [(et[i] - e1[i]) / sqrt(2) for i in range(4)]
e2 = [S.Zero, S.Zero, t**(-p2), S.Zero]
e3 = [S.Zero, S.Zero, S.Zero, t**(-p3)]
sc, W, Ric, m, mb = np_quantities(g, X, l, nv, e2, e3)
assert all(simplify(Ric[i, j]) == S.Zero for i in range(4) for j in range(4))  # vacuum
Psi = [simplify(s_w * x) for x in W]
assert Psi[1] == S.Zero and Psi[3] == S.Zero  # transverse frame
sym_ok = simplify(Psi[0] - Psi[4]) == S.Zero   # symmetric registration Psi_0 = Psi_4
assert sym_ok
q, e = Psi[2], Psi[0]
zeta = simplify(e / q)  # paper: "\zeta=\Psi_0/\Psi_2"
# paper: "w^3=-1/\Psi_2" on the real branch; here -1/Psi_2 > 0, so w is the positive real cube root
w = (-1 / q)**Rational(1, 3)
w = simplify(w)
basis = [l, nv, m, mb]


def frame(cov):
    return [simplify(sum(cov[i] * B[i] for i in range(4))) for B in basis]


def bilsq(V):
    # complex bilinear square of a covector given on (l, n, m, mbar): eta^{ab} V_a V_b with l.n=1, m.mbar=-1
    return 2 * V[0] * V[1] - 2 * V[2] * V[3]


# paper eq. (b): "b=(\lambda,-\sigma,\nu,-\kappa)_{(l,n,m,\bar m)}"
b = [sc['lam'], -sc['sigma'], sc['nu'], -sc['kappa']]
# paper: "Group the remaining coefficients as \[ A=(\rho,-\mu,\tau,-\pi),\qquad"
A = [sc['rho'], -sc['mu'], sc['tau'], -sc['pi']]
# paper: "3A=\dd\log\Psi_2+\zeta b" (checked here as a consistency test of the frame quantities)
dlogq = frame([diff(sympy.log(-q), xx) for xx in X])
slope_ok = all(simplify(3 * A[k] - dlogq[k] - zeta * b[k]) == S.Zero for k in range(4))
# paper eq. (covector-reading): "\Kerr=\Real\!\left[\frac2w-w^2\left(A-\frac{\zeta}{3}b\right)^2\right]"
K_cov = simplify(sympy.re(sympy.expand(2 / w - w**2 * bilsq([A[k] - zeta * b[k] / 3 for k in range(4)]))))
# the intrinsic reading 2/w - g^{-1}(dw, dw) (paper eq. (mass) with real w)
gi = g.inv()
dw = [diff(w, xx) for xx in X]
K_int = simplify(2 / w - sum(gi[i, j] * dw[i] * dw[j] for i in range(4) for j in range(4)))
# paper: "Here $\Psi_2=-9/(49t^2)$ and $w=kt^{2/3}$ with $k=(49/9)^{1/3}$."
k = Rational(49, 9)**Rational(1, 3)
inter_ok = [simplify(q + Rational(9, 49) / t**2) == S.Zero, simplify(w - k * t**Rational(2, 3)) == S.Zero,
            bool(slope_ok), simplify(K_cov - K_int) == S.Zero]
# paper: "Yet $\Kerr=-34t^{-2/3}/(81k)$ varies"
manuscript = -34 * t**Rational(-2, 3) / (81 * k)
ok = simplify(K_cov - manuscript) == S.Zero and all(inter_ok)
verdict = 'AGREES' if ok else 'DIFFERS'
computed = {'K_covector_reading': str(K_cov), 'K_intrinsic': str(K_int), 'Psi2': str(q), 'Psi0': str(e),
            'zeta': str(zeta), 'w': str(w), 'b_on_l_n_m_mbar': [str(x) for x in b],
            'A_on_l_n_m_mbar': [str(x) for x in A], 'weyl_sign_s': str(s_w),
            'stated_intermediates_match': [bool(x) for x in inter_ok]}
paper = {'K': str(manuscript), 'Psi2': '-9/(49 t^2)', 'w': 'k t^(2/3), k = (49/9)^(1/3)'}
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(paper, sort_keys=True))
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'kasner_reading.json'), 'w', encoding='utf-8') as fh:
    json.dump({'computed': computed, 'manuscript': paper, 'verdict': verdict,
               'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
