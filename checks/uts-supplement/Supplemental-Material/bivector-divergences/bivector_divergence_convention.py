"""The divergences of the principal bivector and of its dual on Kerr, in the divergence convention of the paper.

Paper 'The Unrestricted Tidal Sky'. Appendix "Which
type-D geometries pass the two tests?", passage on the conventions of Ferrando and Saez: with
g_F = -g, delta_F = -(divergence), *_F = -*, contractions in g_F, and the Kerr ordering of gradients,
  delta_F U      = (2 Re w/|w|^2) [U(d Re w) + (*_F U)(d Im w)],
  delta_F(*_F U) = (2 Im w/|w|^2) [U(d Re w) + (*_F U)(d Im w)].
The script evaluates both sides on Kerr (Boyer-Lindquist coordinates, Kinnersley tetrad, U = l ^ n, *U = i m ^ mbar
as the paper states), with w the paper's matched inverse cube root (r - i a cos(theta))/M^(1/3). Exact symbolic
arithmetic.

THE CONVENTION (fixed; it is the one the paper states for the index on which the divergence is contracted, and of the four
combinations of the two switches exactly one class reproduces both displayed lines):
  DIV_INDEX  = 'first': (div F)_a = nabla^b F_ba, the derivative contracted with the FIRST index of the bivector,
               indices moved with g_F.
  DELTA_SIGN = -1: delta_F = -div, as the paper states.
(The other member of the same class, DIV_INDEX = 'second' with DELTA_SIGN = +1, gives identical values.)
"""
import json
import os
import sys

import sympy
from sympy import I, Matrix, Rational, S, cos, diff, simplify, sin, sqrt, symbols

t, r, th, ph = symbols('t r theta phi', real=True)
M, a = symbols('M a', positive=True)
X = [t, r, th, ph]
# paper: "Set $\Sigma=r^2+a^2\cos^2\theta$"; Delta_r = r^2 - 2 M r + a^2
Sig = r**2 + a**2 * cos(th)**2
Dr = r**2 - 2 * M * r + a**2
# choice (stated): the Kerr metric in Boyer-Lindquist coordinates, signature (+---) (paper: "Use signature
#   \((+---)\)"), and the Kinnersley tetrad.
g = Matrix([[1 - 2 * M * r / Sig, 0, 0, 2 * M * a * r * sin(th)**2 / Sig],
            [0, -Sig / Dr, 0, 0],
            [0, 0, -Sig, 0],
            [2 * M * a * r * sin(th)**2 / Sig, 0, 0, -(r**2 + a**2 + 2 * M * a**2 * r * sin(th)**2 / Sig) * sin(th)**2]])
gi = simplify(g.inv())
assert simplify(gi[1, 1] + Dr / Sig) == S.Zero and simplify(gi[2, 2] + 1 / Sig) == S.Zero
sqrtg = Sig * sin(th)  # sqrt|det g| on 0 < theta < pi
assert simplify(g.det() + sqrtg**2) == S.Zero
l = [(r**2 + a**2) / Dr, S.One, S.Zero, a / Dr]
n = [(r**2 + a**2) / (2 * Sig), -Dr / (2 * Sig), S.Zero, a / (2 * Sig)]
m = [I * a * sin(th), S.Zero, S.One, I / sin(th)]
m = [x / (sqrt(2) * (r + I * a * cos(th))) for x in m]
mb = [I * (-1) * a * sin(th), S.Zero, S.One, -I / sin(th)]
mb = [x / (sqrt(2) * (r - I * a * cos(th))) for x in mb]


def dot(A, B):
    return simplify(sum(g[i, j] * A[i] * B[j] for i in range(4) for j in range(4)))


assert dot(l, l) == 0 and dot(n, n) == 0 and dot(l, n) == 1 and dot(m, mb) == -1 and dot(m, m) == 0
assert dot(l, m) == 0 and dot(n, m) == 0
# paper: "\(U_{\rm FS}=l\wedge n\) ... with \(\star U_{\rm FS}=i\,m\wedge\bar m\) in our orientation";
# paper: "the Hodge star $\star_F=-\star$"
Uup = Matrix(4, 4, lambda i, j: l[i] * n[j] - n[i] * l[j])
sUup = Matrix(4, 4, lambda i, j: I * (m[i] * mb[j] - mb[i] * m[j]))
sFUup = -sUup
gF = -g  # paper: "the signature $g_F=-g$"


def lowered2(Fup, met):
    return (met * Fup * met.T).applyfunc(simplify)


def div_F(Fup, div_index):
    # (div F)_a = g_F^{bc} nabla_c F_ab (second index) or g_F^{bc} nabla_c F_ba (first index), indices moved with g_F;
    # since nabla commutes with g_F this is (g_F)_ad nabla_c F^dc (second) or (g_F)_ad nabla_c F^cd (first), and
    # nabla_c F^dc = (1/sqrt g) d_c (sqrt g F^dc) for an antisymmetric F.
    if div_index == 'second':
        v = [sum(diff(sqrtg * Fup[d, c], X[c]) for c in range(4)) / sqrtg for d in range(4)]
    else:
        v = [sum(diff(sqrtg * Fup[c, d], X[c]) for c in range(4)) / sqrtg for d in range(4)]
    return [simplify(sum(gF[ad, d] * v[d] for d in range(4))) for ad in range(4)]


# paper: "Their eigenvalue denoted by $w$ is our $\Psi_2$; our $w$ remains the matched inverse cube root."
w = (r - I * a * cos(th)) / M**Rational(1, 3)
Rw, Iw = r / M**Rational(1, 3), -a * cos(th) / M**Rational(1, 3)
assert simplify(sympy.re(sympy.expand(w)) - Rw) == S.Zero
mod2 = Rw**2 + Iw**2


def apply_form(Fup, f):
    # F(df)_a = F_ab (g_F^{-1} df)^b with F_ab lowered by g_F (paper: "use $g_F$ to form contractions")
    Flow = lowered2(Fup, gF)
    gFi = -gi
    up = [sum(gFi[b, c] * diff(f, X[c]) for c in range(4)) for b in range(4)]
    return [simplify(sum(Flow[ad, b] * up[b] for b in range(4))) for ad in range(4)]


# paper: the two displayed lines (right sides)
bracket = [simplify(p + q) for p, q in zip(apply_form(Uup, Rw), apply_form(sFUup, Iw))]
rhs1 = [simplify(2 * Rw / mod2 * x) for x in bracket]
rhs2 = [simplify(2 * Iw / mod2 * x) for x in bracket]
# paper: "Ordered incidence kills $(\star_F U_{\rm FS})(\dd\Real w)$ and $U_{\rm FS}(\dd\Imag w)$."
incid = [simplify(x) for x in apply_form(sFUup, Rw) + apply_form(Uup, Iw)]
div_cache = {}


def evaluate(DIV_INDEX, DELTA_SIGN):
    key = DIV_INDEX
    if key not in div_cache:
        div_cache[key] = (div_F(Uup, DIV_INDEX), div_F(sFUup, DIV_INDEX))
    dU, dsU = div_cache[key]
    dF_U = [simplify(DELTA_SIGN * x) for x in dU]
    dF_sFU = [simplify(DELTA_SIGN * x) for x in dsU]
    q = {}
    for name, got, want in (('line1_delta_F_U', dF_U, rhs1), ('line2_delta_F_starF_U', dF_sFU, rhs2),
                            ('ordered_incidence', incid, [S.Zero] * 8)):
        same = all(simplify(sympy.expand(p - w_)) == S.Zero for p, w_ in zip(got, want))
        q[name] = {'computed': [str(x) for x in got], 'manuscript': [str(x) for x in want],
                   'verdict': 'AGREES' if same else 'DIFFERS'}
    return {'switches': {'DIV_INDEX': DIV_INDEX, 'DELTA_SIGN': DELTA_SIGN}, 'quantities': q,
            'ALL_AGREE': all(v['verdict'] == 'AGREES' for v in q.values())}


DIV_INDEX, DELTA_SIGN = 'first', -1  # the convention fixed at the top of this docstring
row = evaluate(DIV_INDEX, DELTA_SIGN)
print('convention DIV_INDEX=%s DELTA_SIGN=%+d' % (DIV_INDEX, DELTA_SIGN))
for k in sorted(row['quantities']):
    v = row['quantities'][k]
    print('%s computed %s manuscript %s %s' % (k, v['computed'], v['manuscript'], v['verdict']))
print('ALL-AGREE', 'true' if row['ALL_AGREE'] else 'false')
print('AGREES' if row['ALL_AGREE'] else 'DIFFERS')
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'bivector_divergence_convention.json'), 'w', encoding='utf-8') as fh:
    json.dump({'result': row, 'verdict': 'AGREES' if row['ALL_AGREE'] else 'DIFFERS', 'python': sys.version,
               'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
