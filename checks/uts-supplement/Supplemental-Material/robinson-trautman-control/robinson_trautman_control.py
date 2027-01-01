"""The strict type-II Robinson-Trautman control: rho, lambda, nu, Psi_2, Psi_4 and the lower Bianchi residual.

Paper, appendix "Exact curvature-wave equations and their differential content", subsection "Explicit
higher-order source calculations", with the metric of subsection "Checks for the differential atlas" of appendix
"Result index, differential comparisons and vacuum witnesses". From the metric
g = 2 du dr - (3x + 2M/r) du^2 - r^2 (dx^2 + dy^2)/(2 x^3) and l = d_r, the script builds an auxiliary
tetrad, rotates it about l until Psi_3 = 0, and computes rho, lambda, nu, Psi_2, Psi_4 and the two rows of
the lower vacuum Bianchi pair. Exact symbolic arithmetic on r, x, M > 0.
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


# ------------------------------------------------------------------ the Robinson-Trautman witness
s_w = weyl_sign()
u, y = symbols('u y', real=True)
r, x = symbols('r x', positive=True)
M = symbols('M', positive=True)
rp, xp = r, x  # the domain r, x, M > 0 is built into the symbols
X = [u, r, x, y]
# paper (subsection "Checks for the differential atlas"): "For the strict Robinson--Trautman example take
#   $g=2\,\dd u\,\dd r-(3x+2M/r)\dd u^2-r^2(\dd x^2+\dd y^2)/(2x^3)$ with $r,x,M>0$"
H = 3 * x + 2 * M / r
g = Matrix([[-H, 1, 0, 0], [1, 0, 0, 0], [0, 0, -r**2 / (2 * x**3), 0], [0, 0, 0, -r**2 / (2 * x**3)]])
# paper: "($l=\partial_r$ along the repeated ray, $\Psi_3$ removed by the null rotation about $l$ ...)"
# choice: auxiliary tetrad n = d_u + (H/2) d_r, m = x^(3/2) (d_x + i d_y)/r (l.n = 1, m.mbar = -1).
l = [S.Zero, S.One, S.Zero, S.Zero]
n0 = [S.One, H / 2, S.Zero, S.Zero]
e2 = [S.Zero, S.Zero, sqrt(2) * x**Rational(3, 2) / r, S.Zero]
e3 = [S.Zero, S.Zero, S.Zero, sqrt(2) * x**Rational(3, 2) / r]
# Weyl scalars of the auxiliary tetrad, then the null rotation about l with complex parameter a:
# m' = m + a l, n' = n + conj(a) m + a mbar + |a|^2 l (l unchanged); Psi_3 is linear in conj(a) when Psi_0=Psi_1=0.
a1, a2 = symbols('a1 a2', real=True)


def rotated(a1v, a2v):
    m = [(e2[i] + I * e3[i]) / sqrt(2) for i in range(4)]
    mb = [(e2[i] - I * e3[i]) / sqrt(2) for i in range(4)]
    av, ab = a1v + I * a2v, a1v - I * a2v
    nn = [sympy.expand(n0[i] + ab * m[i] + av * mb[i] + (a1v**2 + a2v**2) * l[i]) for i in range(4)]
    f2 = [sympy.expand(e2[i] + sqrt(2) * a1v * l[i]) for i in range(4)]
    f3 = [sympy.expand(e3[i] + sqrt(2) * a2v * l[i]) for i in range(4)]
    return nn, f2, f3


# Psi_3 as a function of the rotation parameter (Weyl tensor of g, contracted with the rotated legs)
G = christoffel(g, X)
Rl_ = riemann_low(g, X, G)
Cw_, Ric_ = weyl_low(g, Rl_, 4)
assert all(simplify(Ric_[i, j]) == S.Zero for i in range(4) for j in range(4))  # vacuum
nn, f2, f3 = rotated(a1, a2)
mr = [(f2[i] + I * f3[i]) / sqrt(2) for i in range(4)]
mbr = [(f2[i] - I * f3[i]) / sqrt(2) for i in range(4)]
Psi3_a = sympy.expand(s_w * contract4(Cw_, l, nn, mbr, nn, 4))
sol = sympy.solve([sympy.re(Psi3_a), sympy.im(Psi3_a)], [a1, a2], dict=True)
assert len(sol) == 1
a1s, a2s = simplify(sol[0][a1]), simplify(sol[0][a2])
nn, f2, f3 = rotated(a1s, a2s)
sc, W, Ric, m, mb = np_quantities(g, X, l, nn, f2, f3)
Psi = [simplify(s_w * w_) for w_ in W]
assert Psi[0] == S.Zero and Psi[1] == S.Zero and Psi[3] == S.Zero
basis = {'D': l, 'Delta': nn, 'delta': m, 'deltabar': mb}


def dirder(name, f):
    return sum(basis[name][i] * diff(f, X[i]) for i in range(4))


P0, P1, P2, P3, P4 = Psi
# lower vacuum Bianchi pair (Newman-Penrose), written with all terms:
#   deltabar Psi_3 - D Psi_4 = (4 eps - rho) Psi_4 - 2 (2 pi + alpha) Psi_3 + 3 lambda Psi_2
#   Delta Psi_3 - delta Psi_4 = (4 beta - tau) Psi_4 - 2 (2 mu + gamma) Psi_3 + 3 nu Psi_2
# (the primed images of the paper's upper pair "(\Delta+\mu-4\gamma)\Psi_0=3\Psi_2\sigma,
#  (\bar\delta+\pi-4\alpha)\Psi_0=3\Psi_2\kappa" at Psi_1 = 0)
res1 = dirder('deltabar', P3) - dirder('D', P4) - ((4 * sc['eps'] - sc['rho']) * P4
                                                  - 2 * (2 * sc['pi'] + sc['alpha']) * P3 + 3 * sc['lam'] * P2)
res2 = dirder('Delta', P3) - dirder('delta', P4) - ((4 * sc['beta'] - sc['tau']) * P4
                                                   - 2 * (2 * sc['mu'] + sc['gam']) * P3 + 3 * sc['nu'] * P2)
pos = {r: rp, x: xp}
vals = {'rho': sc['rho'], 'lambda': sc['lam'], 'nu': sc['nu'], 'Psi2': P2, 'Psi4': P4,
        'lower_bianchi_residual_1': res1, 'lower_bianchi_residual_2': res2}
vals = {k: simplify(sympy.expand(v_.subs(pos))) for k, v_ in vals.items()}
# paper: "In this tetrad $\rho=-1/r$, $\lambda=3x^2/(2M)$ and $\nu=3x^{5/2}(2M+rx)/(4M^2)$. Here
#         $\Psi_2=-M/r^3$, $\Psi_4=3x^2(rx-3M)/(2Mr^2)$. The lower Bianchi residual vanishes exactly."
paper = {'rho': -1 / rp, 'lambda': 3 * xp**2 / (2 * M), 'nu': 3 * xp**Rational(5, 2) * (2 * M + rp * xp) / (4 * M**2),
         'Psi2': -M / rp**3, 'Psi4': 3 * xp**2 * (rp * xp - 3 * M) / (2 * M * rp**2),
         'lower_bianchi_residual_1': S.Zero, 'lower_bianchi_residual_2': S.Zero}
checks = {k: simplify(vals[k] - paper[k]) == S.Zero for k in paper}
verdict = 'AGREES' if all(checks.values()) else 'DIFFERS'
computed = {k: str(v_) for k, v_ in vals.items()}
computed['rotation_parameter'] = str(simplify((a1s + I * a2s).subs(pos)))
computed['kappa_sigma'] = [str(simplify(sc['kappa'])), str(simplify(sc['sigma']))]
computed['per_item_match'] = {k: bool(v_) for k, v_ in checks.items()}
computed['weyl_sign_s'] = str(s_w)
paper_s = {k: str(v_) for k, v_ in paper.items()}
paper_s['rotation_parameter_stated'] = 'r x^(3/2)/(2M)'
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(paper_s, sort_keys=True))
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'robinson_trautman_control.json'), 'w', encoding='utf-8') as fh:
    json.dump({'computed': computed, 'manuscript': paper_s, 'verdict': verdict,
               'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
