"""The regularity tensor on a vector: Q(e,e) = 3|Psi_2|^2 [U(e) (x) (*_F U)(e) + (*_F U)(e) (x) U(e)].

Paper, appendix "Which type-D geometries pass the two tests?", subsection "The two-coordinate family and
its principal planes" (the passage in the conventions of Ferrando and Saez). At one event, in an orthonormal
frame adapted to the principal null tetrad, the script builds the general type-D Weyl tensor (only Psi_2 =
a + i b nonzero, Weyl sign fixed by Psi_2 = -M/r^3 in Schwarzschild), the Hodge star with
eps(l,n,m,mbar) = -i, the star *_F = -*, the metric g_F = -g, the tensor Q = (Im Psi_2) C + (Re Psi_2) *_F C
and the bivector U = l ^ n, and compares Q(e,e) with the display for a generic vector e. Exact arithmetic.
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


# ------------------------------------------------------------------ type-D Weyl tensor at one event
s_w = weyl_sign()  # Psi_k = s_w * C(...) as in the toolkit (paper: "the Weyl sign by $\Psi_2=-M/r^3$ in Schwarzschild")
eta = sympy.diag(1, -1, -1, -1)  # orthonormal frame e_0..e_3 of g, signature (+---)
pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
cs = {}
for P in range(6):
    for Qp in range(P, 6):
        cs[(P, Qp)] = symbols('c_%d_%d' % (P, Qp), real=True)


def pair_index(a, b):
    if a == b:
        return None, 0
    if a < b:
        return pairs.index((a, b)), 1
    return pairs.index((b, a)), -1


def Cgen(a, b, c, d):
    P, s1 = pair_index(a, b)
    Qp, s2 = pair_index(c, d)
    if s1 == 0 or s2 == 0:
        return S.Zero
    key = (min(P, Qp), max(P, Qp))
    return s1 * s2 * cs[key]


def contract(Cf, A, B, Cv, Dv):
    return sympy.expand(sum(Cf(a, b, c, d) * A[a] * B[b] * Cv[c] * Dv[d]
                            for a in range(4) for b in range(4) for c in range(4) for d in range(4)))


sq = sqrt(2)
lt = [1 / sq, 1 / sq, 0, 0]
nt = [1 / sq, -1 / sq, 0, 0]
mt = [0, 0, 1 / sq, I / sq]
mbt = [0, 0, 1 / sq, -I / sq]
a_, b_ = symbols('a b', real=True)  # Psi_2 = a + i b
eqs = [Cgen(0, 1, 2, 3) + Cgen(0, 2, 3, 1) + Cgen(0, 3, 1, 2)]  # cyclic identity
for b in range(4):
    for d in range(b, 4):
        eqs.append(sum(eta[a, a] * Cgen(a, b, a, d) for a in range(4)))  # trace-free
targets = [(lt, mt, lt, mt, S.Zero), (lt, nt, lt, mt, S.Zero), (lt, mt, mbt, nt, a_ + I * b_),
           (lt, nt, mbt, nt, S.Zero), (nt, mbt, nt, mbt, S.Zero)]
for A, B, Cv, Dv, val in targets:
    ex = sympy.expand(s_w * contract(Cgen, A, B, Cv, Dv) - val)
    eqs += [sympy.re(ex), sympy.im(ex)]
sol = sympy.solve(eqs, list(cs.values()), dict=True)
assert len(sol) == 1 and len(sol[0]) == len(cs)
csol = {k: sympy.expand(v_.subs(sol[0])) for k, v_ in cs.items()}


def C(a, b, c, d):
    return sympy.expand(Cgen(a, b, c, d).subs(sol[0]))


# ------------------------------------------------------------------ orientation and stars
# paper: "Fix the orientation by $\varepsilon(l,n,m,\bar m)=-i$"
e0123 = symbols('e0123')
eps_val = sympy.expand(sum(e0123 * sympy.LeviCivita(a, b, c, d) * lt[a] * nt[b] * mt[c] * mbt[d]
                           for a in range(4) for b in range(4) for c in range(4) for d in range(4)))
e0123v = sympy.solve(eps_val + I, e0123)[0]


def eps(a, b, c, d):
    return e0123v * sympy.LeviCivita(a, b, c, d)


def star_pair(F2):
    """(*F)_ab = (1/2) eps_ab^{cd} F_cd for a covariant two-form F2(a,b); indices raised with eta."""
    return lambda a, b: sympy.expand(sum(eps(a, b, c, d) * eta[c, c] * eta[d, d] * F2(c, d)
                                         for c in range(4) for d in range(4)) / 2)


lo = lambda V: [eta[a, a] * V[a] for a in range(4)]  # lower with g
U = lambda a, b: lo(lt)[a] * lo(nt)[b] - lo(nt)[a] * lo(lt)[b]   # U = l ^ n (covariant)
mmb = lambda a, b: lo(mt)[a] * lo(mbt)[b] - lo(mbt)[a] * lo(mt)[b]
sU = star_pair(U)
# paper: "with \(\star U_{\rm FS}=i\,m\wedge\bar m\) in our orientation" (stated intermediate)
starU_ok = all(simplify(sU(a, b) - I * mmb(a, b)) == S.Zero for a in range(4) for b in range(4))
# paper: "Here use the signature $g_F=-g$, the divergence $\delta_F=-\nabla\cdot$ and the Hodge star
#         $\star_F=-\star$ ... In the following displays use $g_F$ to form contractions."
# choice: "use $g_F$ to form contractions" is read literally: the Weyl tensor's indices are lowered with g_F,
#         C_F,abcd = (g_F)_ae C^e_bcd = -C_abcd; a two-form lowered twice and the star (two raised indices)
#         are unchanged by g -> -g.
CF = lambda a, b, c, d: -C(a, b, c, d)
starF_CF = lambda a, b, c, d: -sympy.expand(sum(eps(a, b, e, f) * eta[e, e] * eta[f, f] * CF(e, f, c, d)
                                               for e in range(4) for f in range(4)) / 2)
# paper: "Their tensor $Q=(\Imag\Psi_2)C+(\Real\Psi_2)\star_F C$, with $C$ the Weyl tensor"
Qt = lambda a, b, c, d: b_ * CF(a, b, c, d) + a_ * starF_CF(a, b, c, d)
ev = symbols('e0:4', real=True)
QeeM = Matrix(4, 4, lambda a, c: sympy.expand(sum(Qt(a, b, c, d) * ev[b] * ev[d] for b in range(4) for d in range(4))))
UeV = [sympy.expand(sum(U(a, b) * ev[b] for b in range(4))) for a in range(4)]
sFU = lambda a, b: -sU(a, b)  # *_F U = - * U
sFUeV = [sympy.expand(sum(sFU(a, b) * ev[b] for b in range(4))) for a in range(4)]
# paper: "Q(e,e)=3|\Psi_2|^2\left[U_{\rm FS}(e)\otimes(\star_F U_{\rm FS})(e)+(\star_F U_{\rm FS})(e)\otimes U_{\rm FS}(e)\right]."
mod2 = a_**2 + b_**2
RHS = Matrix(4, 4, lambda a, c: sympy.expand(3 * mod2 * (UeV[a] * sFUeV[c] + sFUeV[a] * UeV[c])))
diffM = (QeeM - RHS).applyfunc(simplify)
ok_display = all(diffM[i, j] == S.Zero for i in range(4) for j in range(4))
# record the coefficient actually found: Q(e,e) = k * [U(e) (x) *_F U(e) + *_F U(e) (x) U(e)]
kk = symbols('kk')
cand = (QeeM - kk * (RHS / (3 * mod2))).applyfunc(sympy.expand)
ksol = sympy.solve([cand[i, j] for i in range(4) for j in range(4) if cand[i, j] != 0], kk, dict=True)
k_found = str(sympy.factor(ksol[0][kk])) if len(ksol) == 1 else 'no single multiple'
ok = ok_display and starU_ok
verdict = 'AGREES' if ok else 'DIFFERS'
computed = {'coefficient_k_in_Qee_equals_k_times_bracket': k_found, 'display_holds': bool(ok_display),
            'star_U_equals_i_m_wedge_mbar': bool(starU_ok), 'eps_0123_orthonormal': str(e0123v),
            'weyl_sign_s': str(s_w)}
paper = {'Q(e,e)': '3|Psi_2|^2 [U(e) (x) (*_F U)(e) + (*_F U)(e) (x) U(e)]', 'coefficient_k': '3*(a**2 + b**2)'}
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(paper, sort_keys=True))
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'regularity_tensor.json'), 'w', encoding='utf-8') as fh:
    json.dump({'computed': computed, 'manuscript': paper, 'verdict': verdict,
               'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
