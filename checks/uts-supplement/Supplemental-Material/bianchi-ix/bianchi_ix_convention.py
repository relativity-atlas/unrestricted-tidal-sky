"""Diagonal vacuum Bianchi IX: the rank of DY, the matched variation and two determinants, in the paper's convention.

Paper 'The Unrestricted Tidal Sky'. Appendix "Wave-source
recovery and limitations of extreme-only evolution", subsection "Limitations of extreme-only development".

In the six variables (n1,n2,n3,h1,h2,h3) of diagonal vacuum Bianchi IX the script builds the orthonormal frame with
[e_j,e_k] = +n_i e_i and [e_0,e_i] = -h_i e_i, its curvature, the vacuum evolution, the electric and magnetic Weyl
parts and the self-dual eigenvalues Q_i, and evaluates at the stated base point the printed quantities: Q(x_0),
rank DY, DY(v), D psi-ddot(v), D Re I(v), the matched variation of (Re I, Im I), the unit time-shift variation,
their determinant, and det D(Y, Re I). Exact rational arithmetic throughout.

THE CONVENTION (fixed; it is the one the paper states, and of the eight sign combinations of S_E, S_B, S_PSI exactly
one class reproduces all printed values at once):
  S_E   = -1: the frame metric used to lower the indices of the Weyl tensor is S_E*diag(1,-1,-1,-1), and
          E_ij = C(e_0, e_i, e_0, e_j) in that lowering; equivalently E_ij = -C(e_0, e_i, e_0, e_j) with the Weyl
          tensor lowered in the paper's signature (+---).
  S_B   = +1: the orientation epsilon_123 = +1 in B_ij = eps_i^kl D_k K_lj, as stated.
  S_PSI = +1: Q_i = E_ii + i B_ii.
In words: the self-dual eigenvalues are Q_i = -C(e_0,e_i,e_0,e_i) + i B_ii, with the Weyl tensor lowered in
signature (+---) and B_ij as stated. (The other member of the same class, S_E = +1, S_B = -1, S_PSI = -1, gives
identical values.)
"""
import json
import os
import sys

import sympy
from sympy import I, Matrix, Rational, S, expand, simplify, symbols

n1, n2, n3, h1, h2, h3 = symbols('n1 n2 n3 h1 h2 h3', real=True)
hd1, hd2, hd3 = symbols('hd1 hd2 hd3', real=True)
xs = [n1, n2, n3, h1, h2, h3]
nn, hh, hd = [n1, n2, n3], [h1, h2, h3], [hd1, hd2, hd3]
eta = sympy.diag(1, -1, -1, -1)  # paper: "Use signature \((+---)\)"

# paper: "Use $(n_1,n_2,n_3,h_1,h_2,h_3)$ with $n_i=a_i/(a_ja_k)$ and $h_i=\dot a_i/a_i$ for the diagonal
#               scale factors $a_i$"; paper: "$[e_j,e_k]=+n_ie_i$".
# With e_i = a_i^{-1} X_i one has [e_0, e_i] = -h_i e_i, and d/dt n_i = n_i (h_i - h_j - h_k).
Cc = [[[S.Zero] * 4 for _ in range(4)] for _ in range(4)]  # Cc[c][a][b]: [e_a, e_b] = Cc^c_ab e_c
for i in range(3):
    Cc[1 + i][0][1 + i] = -hh[i]
    Cc[1 + i][1 + i][0] = hh[i]
for (i, j, k) in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
    Cc[1 + i][1 + j][1 + k] = nn[i]
    Cc[1 + i][1 + k][1 + j] = -nn[i]
ndot = [nn[0] * (hh[0] - hh[1] - hh[2]), nn[1] * (hh[1] - hh[2] - hh[0]), nn[2] * (hh[2] - hh[0] - hh[1])]
flow_sym = ndot + hd  # time derivative of (n, h) with the h-rates still symbols


def Cl(c, a, b):
    return eta[c, c] * Cc[c][a][b]


# Koszul formula for a frame with constant metric: Gam_{c|ab} = g(e_c, nabla_{e_a} e_b). The connection does not
# depend on the overall sign of the metric, so it is the same for both values of S_E.
Gl = [[[(Cl(c, a, b) - Cl(a, b, c) + Cl(b, c, a)) / 2 for b in range(4)] for a in range(4)] for c in range(4)]
Gu = [[[eta[c, c] * Gl[c][a][b] for b in range(4)] for a in range(4)] for c in range(4)]  # Gu[c][a][b] = Gam^c_ab


def e_der(a, f):
    # spatial homogeneity: only e_0 = d/dt acts, through the flow of (n, h)
    if a != 0:
        return S.Zero
    return sum(sympy.diff(f, xs[k]) * flow_sym[k] for k in range(6))


# R^d_{cab} with R(X,Y)Z = nabla_X nabla_Y Z - nabla_Y nabla_X Z - nabla_[X,Y] Z (independent of the switches)
def Rup_f(d, c, a, b):
    v = e_der(a, Gu[d][b][c]) - e_der(b, Gu[d][a][c])
    v += sum(Gu[e][b][c] * Gu[d][a][e] - Gu[e][a][c] * Gu[d][b][e] - Cc[e][a][b] * Gu[d][e][c] for e in range(4))
    return expand(v)


Rup = {(d, c, a, b): Rup_f(d, c, a, b) for d in range(4) for c in range(4) for a in range(4) for b in range(4)}
Ric = Matrix(4, 4, lambda b, d: expand(sum(Rup[(a, b, a, d)] for a in range(4))))  # Ric_bd = R^a_bad
# vacuum evolution: the spatial Ricci rows R_ii = 0 fix the h-rates
sol = sympy.solve([Ric[1, 1], Ric[2, 2], Ric[3, 3]], hd, dict=True)
assert len(sol) == 1
hdot = [expand(sol[0][x]) for x in hd]
flow = ndot + hdot
assert all(expand(Ric[i, j].subs(sol[0])) == S.Zero for i in range(4) for j in range(4) if i != j)
# choice (stated): c is the vacuum Hamiltonian constraint c = (3)R + K^2 - K_ij K^ij with K_ij = -h_i delta_ij
#   (paper: "K_{ij}=-h_i\delta_{ij}"), (3)R the scalar curvature of the slice computed from the spatial frame.
C3 = [[[Cc[1 + c][1 + a][1 + b] for b in range(3)] for a in range(3)] for c in range(3)]
G3 = [[[(C3[c][a][b] - C3[a][b][c] + C3[b][c][a]) / 2 for b in range(3)] for a in range(3)] for c in range(3)]


def R3up(d, c, a, b):
    return expand(sum(G3[e][b][c] * G3[d][a][e] - G3[e][a][c] * G3[d][b][e] - C3[e][a][b] * G3[d][e][c] for e in range(3)))


Ric3 = Matrix(3, 3, lambda b, d: sum(R3up(a, b, a, d) for a in range(3)))
R3 = expand(sum(Ric3[i, i] for i in range(3)))
Kij = sympy.diag(-h1, -h2, -h3)
c_ham = expand(R3 + Kij.trace()**2 - sum(Kij[i, j]**2 for i in range(3) for j in range(3)))
ratio00 = simplify(expand(Ric[0, 0].subs(sol[0])) / c_ham)  # recorded consistency: R_00 on the evolution over c


def DK(k, l, j):
    return -sum(G3[mm][k][l] * Kij[mm, j] for mm in range(3)) - sum(G3[mm][k][j] * Kij[l, mm] for mm in range(3))


# paper: "$B_{ij}=\varepsilon_i{}^{kl}D_kK_{lj}$ with $\varepsilon_{123}=+1$, $K_{ij}=-h_i\delta_{ij}$ and $[e_j,e_k]=+n_ie_i$"
#   (D the spatial covariant derivative; K depends on t only; indices moved with delta_ij; eps_123 = S_B)
B0 = Matrix(3, 3, lambda i, j: expand(sum(sympy.LeviCivita(i, k, l) * DK(k, l, j) for k in range(3) for l in range(3))))
# paper: "base point $x_0=(1,2,3,1,-2,0)$ and $v=(-1455,720,579,-364,2611,1149)$"
x0 = dict(zip(xs, [1, 2, 3, 1, -2, 0]))
v = Matrix([-1455, 720, 579, -364, 2611, 1149])


def tdot(f):
    return expand(sum(sympy.diff(f, xs[k]) * flow[k] for k in range(6)))


def grad(f):
    return Matrix([[sympy.diff(f, x) for x in xs]]).subs(x0)


# ---------------------------------------------------------------- the paper's printed values
# paper: "then $Q(x_0)=(-2+i,-2-4i,4+3i)$. At a strict-I base point the existing calculation gives
#          $\operatorname{rank}DY=5$."
# paper: " DY(v)=0,\qquad D\ddot\psi(v)=55397-56871i,\qquad"
# paper: " D\Real I(v)=-3099 ."
# paper: "The matched variation of $(\Real I,\Imag I)$ is $(-3099,17607)$, whereas a unit proper-time shift gives
#          $(269,-42)$. Their determinant is $-4606125$." and "Conversely $\det D(Y,\Real I)=15495/4$ there"
PAPER = {
    'Q_x0': [-2 + I, -2 - 4 * I, 4 + 3 * I],
    'rank_DY': [5],
    'DY_v': [0, 0, 0, 0, 0],
    'Dpsiddot_v': [55397 - 56871 * I],
    'DReI_v': [-3099],
    'matched_variation_ReI_ImI': [-3099, 17607],
    'timeshift_variation_ReI_ImI': [269, -42],
    'det_matched_timeshift': [-4606125],
    'det_D_Y_ReI': [Rational(15495, 4)],
}
CLAIMS = {'rank': ['Q_x0', 'rank_DY'], 'psi_derivative': ['DY_v', 'Dpsiddot_v', 'DReI_v', 'Q_x0'],
          'determinant': ['matched_variation_ReI_ImI', 'timeshift_variation_ReI_ImI', 'det_matched_timeshift', 'DReI_v'],
          'real_determinant': ['det_D_Y_ReI', 'Q_x0']}


def evaluate(S_E, S_B, S_PSI):
    gl = S_E * eta  # the metric used to lower indices (S_E: the signature of the all-lower Weyl tensor)
    Rl = {(a, b, c, d): gl[a, a] * Rup[(a, b, c, d)] for a in range(4) for b in range(4) for c in range(4)
          for d in range(4)}
    Rs = expand(sum(gl[b, b] * Ric[b, b] for b in range(4)))  # g^{bd} R_bd, with g^{-1} = S_E eta

    def Cw(a, b, c, d):
        w = Rl[(a, b, c, d)]
        w -= (gl[a, c] * Ric[b, d] - gl[a, d] * Ric[b, c] - gl[b, c] * Ric[a, d] + gl[b, d] * Ric[a, c]) / 2
        w += Rs * (gl[a, c] * gl[b, d] - gl[a, d] * gl[b, c]) / 6
        return expand(w.subs(sol[0]))

    E = Matrix(3, 3, lambda i, j: Cw(0, 1 + i, 0, 1 + j))  # E_ij = C(e_0, e_i, e_0, e_j)
    Bm = S_B * B0
    assert all(E[i, j] == S.Zero and Bm[i, j] == S.Zero for i in range(3) for j in range(3) if i != j)
    # Q_i = S_PSI (E_ii + i B_ii); paper: "the spatially homogeneous self-dual Weyl eigenvalues $Q_i$ yield
    # both registered extremes from $\psi=(Q_2-Q_3)/2$"; I = (Q1^2 + Q2^2 + Q3^2)/2 (choice as in the first version)
    Qr = [S_PSI * E[i, i] for i in range(3)]
    Qi = [S_PSI * Bm[i, i] for i in range(3)]
    psi_r, psi_i = (Qr[1] - Qr[2]) / 2, (Qi[1] - Qi[2]) / 2
    I_r = expand(sum(Qr[i]**2 - Qi[i]**2 for i in range(3)) / 2)
    I_i = expand(sum(2 * Qr[i] * Qi[i] for i in range(3)) / 2)
    psid_r, psid_i = tdot(psi_r), tdot(psi_i)
    psidd_r, psidd_i = tdot(psid_r), tdot(psid_i)
    # paper: "$Y=(c,\Real\psi,\Imag\psi,\Real\dot\psi,\Imag\dot\psi)$"
    Y = [c_ham, psi_r, psi_i, psid_r, psid_i]
    J = Matrix([[sympy.diff(f, x) for x in xs] for f in Y]).subs(x0)
    DYv = list(J * v)
    Dpsidd_v = (grad(psidd_r) * v)[0] + I * (grad(psidd_i) * v)[0]
    DI_v = [(grad(I_r) * v)[0], (grad(I_i) * v)[0]]
    F0 = Matrix([f.subs(x0) for f in flow])
    DI_F = [(grad(I_r) * F0)[0], (grad(I_i) * F0)[0]]
    det2 = Matrix([[DI_v[0], DI_F[0]], [DI_v[1], DI_F[1]]]).det()
    det6 = Matrix([[sympy.diff(f, x) for x in xs] for f in Y + [I_r]]).subs(x0).det()
    computed = {
        'Q_x0': [expand(Qr[i].subs(x0) + I * Qi[i].subs(x0)) for i in range(3)],
        'rank_DY': [J.rank()],
        'DY_v': DYv,
        'Dpsiddot_v': [expand(Dpsidd_v)],
        'DReI_v': [DI_v[0]],
        'matched_variation_ReI_ImI': DI_v,
        'timeshift_variation_ReI_ImI': DI_F,
        'det_matched_timeshift': [det2],
        'det_D_Y_ReI': [det6],
    }
    quantities = {}
    for k, want in PAPER.items():
        got = computed[k]
        same = len(got) == len(want) and all(simplify(sympy.sympify(g) - sympy.sympify(w)) == S.Zero
                                              for g, w in zip(got, want))
        quantities[k] = {'computed': [str(x) for x in got], 'manuscript': [str(x) for x in want],
                         'verdict': 'AGREES' if same else 'DIFFERS'}
    claims = {c: ('AGREES' if all(quantities[q]['verdict'] == 'AGREES' for q in qs) else 'DIFFERS')
              for c, qs in CLAIMS.items()}
    return {'switches': {'S_E': S_E, 'S_B': S_B, 'S_PSI': S_PSI}, 'quantities': quantities, 'claims': claims,
            'ALL_AGREE': all(q['verdict'] == 'AGREES' for q in quantities.values()),
            'base_point_constraint_c': str(c_ham.subs(x0))}


S_E, S_B, S_PSI = -1, 1, 1  # the convention fixed at the top of this docstring
row = evaluate(S_E, S_B, S_PSI)
print('convention S_E=%+d S_B=%+d S_PSI=%+d' % (S_E, S_B, S_PSI))
for k in PAPER:
    q = row['quantities'][k]
    print('%s computed %s manuscript %s %s' % (k, q['computed'], q['manuscript'], q['verdict']))
for c in sorted(row['claims']):
    print(c, row['claims'][c])
print('ALL-AGREE', 'true' if row['ALL_AGREE'] else 'false')
print('AGREES' if row['ALL_AGREE'] else 'DIFFERS')
print('R00 over c on the evolution:', ratio00)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'bianchi_ix_convention.json'), 'w', encoding='utf-8') as fh:
    json.dump({'result': row, 'verdict': 'AGREES' if row['ALL_AGREE'] else 'DIFFERS', 'R00_over_c': str(ratio00),
               'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
