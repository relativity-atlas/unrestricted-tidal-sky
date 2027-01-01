"""The defining reading of the Gowdy extremes: -4 e^(2B) psi_s = d_s w_s + (1/t - 2 d_s B) w_s.

Paper, appendix "Exact curvature-wave equations and their differential content", subsection
"Restricted closure in polarized Gowdy". From the polarized Gowdy metric and the stated frame the script computes the Weyl scalars
Psi_0 and Psi_4 (the two real extremes), imposes the stated vacuum equations (the wave equation and the
two quadratures for B, whose consistency with the Ricci tensor is checked), and tests the displayed
relation for both signs s = +1, -1 as an identity in the remaining free jet. Exact symbolic arithmetic.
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


# ------------------------------------------------------------------ polarized Gowdy, curvature in the stated frame
s_w = weyl_sign()
t = symbols('t', positive=True)
x, yy, zz = symbols('x y z', real=True)
X = [t, x, yy, zz]
Pf = sympy.Function('P')(t, x)
Bf = sympy.Function('B')(t, x)
# paper: "take the metric $e^{2B}(-\dd t^2+\dd x^2)+t(e^P\dd y^2+e^{-P}\dd z^2)$, the null legs
#         $l,n=e^{-B}(\partial_t\pm\partial_x)/\sqrt2$ and the screen leg $m=(e^{-P/2}\partial_y+ie^{P/2}\partial_z)/\sqrt{2t}$"
# choice: the displayed metric has signature (-+++); the paper's conventions are (+---) with l.n = 1,
#         m.mbar = -1 ("In the signature and tetrad normalization of this paper"), so the computation uses
#         g = -(displayed metric), for which the stated legs satisfy l.n = 1 and m.mbar = -1.
g = -sympy.diag(-sympy.exp(2 * Bf), sympy.exp(2 * Bf), t * sympy.exp(Pf), t * sympy.exp(-Pf))
l = [sympy.exp(-Bf) / sqrt(2), sympy.exp(-Bf) / sqrt(2), S.Zero, S.Zero]
nv = [sympy.exp(-Bf) / sqrt(2), -sympy.exp(-Bf) / sqrt(2), S.Zero, S.Zero]
e2 = [S.Zero, S.Zero, sympy.exp(-Pf / 2) / sqrt(t), S.Zero]
e3 = [S.Zero, S.Zero, S.Zero, sympy.exp(Pf / 2) / sqrt(t)]
sc, W, Ric, m, mb = np_quantities(g, X, l, nv, e2, e3)
Psi = [simplify(s_w * w_) for w_ in W]
# jet variables
p0, b0, pt, px, ptt, ptx, pxx = symbols('p0 b0 pt px ptt ptx pxx', real=True)
bt, bx, btt, btx, bxx = symbols('bt bx btt btx bxx', real=True)
D = sympy.Derivative
jet = {D(Pf, t, 2): ptt, D(Pf, x, 2): pxx, D(Pf, t, x): ptx, D(Pf, x, t): ptx,
       D(Bf, t, 2): btt, D(Bf, x, 2): bxx, D(Bf, t, x): btx, D(Bf, x, t): btx,
       D(Pf, t): pt, D(Pf, x): px, D(Bf, t): bt, D(Bf, x): bx}


def to_jet(f):
    f = sympy.expand(f.doit())
    for k in [D(Pf, t, 2), D(Pf, x, 2), D(Pf, t, x), D(Bf, t, 2), D(Bf, x, 2), D(Bf, t, x)]:
        f = f.subs(k, jet[k])
    f = f.subs({D(Pf, t): pt, D(Pf, x): px, D(Bf, t): bt, D(Bf, x): bx})
    return sympy.expand(f.subs({Pf: p0, Bf: b0}))


# paper: "put $w_s=P_t+sP_x$" and "The vacuum equations give
#         \partial_{-s}w_s=-\frac{w_s+w_{-s}}{2t},\qquad \partial_sB=-\frac1{4t}+\frac t4w_s^2"
wp, wm = pt + px, pt - px
vac1 = {bt: -1 / (4 * t) + t * (wp**2 + wm**2) / 8, bx: t * (wp**2 - wm**2) / 8}
# second derivatives of B from the quadratures (P_tt kept, replaced afterwards by the wave equation)
wp_t, wm_t, wp_x, wm_x = ptt + ptx, ptt - ptx, ptx + pxx, ptx - pxx
vac2 = {btt: 1 / (4 * t**2) + (wp**2 + wm**2) / 8 + t * (2 * wp * wp_t + 2 * wm * wm_t) / 8,
        btx: t * (2 * wp * wp_x + 2 * wm * wm_x) / 8,
        bxx: t * (2 * wp * wp_x - 2 * wm * wm_x) / 8}
# the wave equation: d_{-}w_+ = (d_t - d_x)(P_t + P_x) = P_tt - P_xx = -(w_+ + w_-)/(2t) = -P_t/t
wave = {ptt: pxx - pt / t}


def on_shell(f):
    f = sympy.expand(to_jet(f))
    f = sympy.expand(f.subs(vac2))
    f = sympy.expand(f.subs(vac1))
    f = sympy.expand(f.subs(wave))
    return simplify(f)


vacuum_ok = all(on_shell(Ric[i, j]) == S.Zero for i in range(4) for j in range(4))
assert vacuum_ok
assert on_shell(Psi[1]) == S.Zero and on_shell(Psi[3]) == S.Zero
# choice: the two real extremes are psi_+ = Psi_0 (along l, the d_+ leg) and psi_- = Psi_4 (along n).
psi = {1: on_shell(Psi[0]), -1: on_shell(Psi[4])}
w = {1: wp, -1: wm}
ds_B = {s: vac1[bt] + s * vac1[bx] for s in (1, -1)}
# d_s w_s = (d_t + s d_x)(P_t + s P_x) = P_tt + 2 s P_tx + P_xx
ds_w = {s: sympy.expand((ptt + 2 * s * ptx + pxx).subs(wave)) for s in (1, -1)}
# ------------------------------------------------------------------ the displayed relation
# paper: "and the frame contractions of the curvature give \[ -4e^{2B}\psi_s=\partial_sw_s+(t^{-1}-2\partial_sB)w_s . \]"
lhs = {s: simplify(-4 * sympy.exp(2 * b0) * psi[s]) for s in (1, -1)}
rhs = {s: simplify(sympy.expand(ds_w[s] + (1 / t - 2 * ds_B[s]) * w[s])) for s in (1, -1)}
diffs = {s: simplify(sympy.expand(lhs[s] - rhs[s])) for s in (1, -1)}
ok = all(diffs[s] == S.Zero for s in (1, -1)) and vacuum_ok
verdict = 'AGREES' if ok else 'DIFFERS'
computed = {'minus4_e2B_psi_plus': str(lhs[1]), 'minus4_e2B_psi_minus': str(lhs[-1]),
            'difference_s_plus': str(diffs[1]), 'difference_s_minus': str(diffs[-1]),
            'stated_vacuum_equations_kill_Ricci': bool(vacuum_ok), 'weyl_sign_s': str(s_w)}
paper = {'relation': '-4 e^(2B) psi_s = d_s w_s + (1/t - 2 d_s B) w_s, s = +1, -1',
         'rhs_s_plus': str(rhs[1]), 'rhs_s_minus': str(rhs[-1])}
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(paper, sort_keys=True))
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'gowdy_extremes.json'), 'w', encoding='utf-8') as fh:
    json.dump({'computed': computed, 'manuscript': paper, 'verdict': verdict,
               'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
