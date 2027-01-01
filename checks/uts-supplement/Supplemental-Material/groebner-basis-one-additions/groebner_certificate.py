"""Explicit certificate that the ideal with Groebner basis one contains 1.

Paper 'The Unrestricted Tidal Sky'. Appendix passage on acceleration: "an exact elimination over the rationals, whose
ideal has Gr\"obner basis one, ... (the ideal combines the coefficient equations of constancy with auxiliary
variables imposing a nonzero acceleration and a nonzero cube-root factor; two independent engines agree)".

The script rebuilds the 21 generators g_1..g_21 of that ideal from their definitions (the 18 nonzero coefficients, as
polynomials in (W, X), of Re E - K0 m^4 Z F^2; the relation B P + 2 Re(gamma^3) = 0; t a - 1; s (g1^2 + g2^2) - 1),
reads the 21 cofactors h_1..h_21 from the file groebner_cofactors.json beside it (they were produced by a lift in
Singular through SageMath 10.9; the checker itself uses SymPy only), checks that the generators stored in that file are
the rebuilt ones, and verifies exactly that
        h_1 g_1 + ... + h_21 g_21 = 1
by expanding the left side over the rationals. An identity of this kind proves that the ideal contains 1, i.e. that the
equations have no common solution, independently of any Groebner-basis engine.
usage: python3 groebner_certificate.py [--perturb]   (--perturb adds 1 to one cofactor: a must-fail control)
"""
import hashlib
import json
import os
import platform
import sys

import sympy
from sympy import I, Poly, QQ, S, expand, symbols, sympify

a, B, N, P, Q, g1, g2, K0, W, X, t, s = symbols('a B N P Q g1 g2 K0 W X t s')
# definitions (rebuilt from their definitions; all symbols real, conjugation = I -> -I on an expanded polynomial):
gam = g1 + I * g2
gamb = g1 - I * g2
m4 = (g1**2 + g2**2)**2
P1 = expand(((g1 + I * g2)**3 - (g1 - I * g2)**3) / I)   # 2 Im(gamma^3)
ReG3 = expand(((g1 + I * g2)**3 + (g1 - I * g2)**3) / 2)   # Re(gamma^3)
F = 1 + a * W * X
Z = B**2 * W**2 + X**2
cW = -a**2 * B**2 * Q * W**4 + a * P1 * W**3 + N * W**2 + P * W + Q
cX = -a**2 * Q * X**4 + a * P * X**3 - N * X**2 + P1 * X + B**2 * Q
E = expand(2 * F**3 * m4 * gam * (B * W - I * X) + gamb**2 * (cW * (B - I * a * X**2)**2 + cX * (I - a * B * W**2)**2))
ReE = expand((E + E.subs(I, -I)) / 2)
assert not ReE.has(I)
Iden = Poly(expand(ReE - K0 * m4 * Z * F**2), W, X)
eqs = [expand(cf) for cf in Iden.coeffs() if cf != 0]
rel = expand(B * P + 2 * ReG3)
gens = eqs + [rel, t * a - 1, s * (g1**2 + g2**2) - 1]

here = os.path.dirname(os.path.abspath(__file__))
data_path = os.path.join(here, 'groebner_cofactors.json')
raw = open(data_path, 'rb').read()
data = json.loads(raw.decode('utf-8'))
loc = {str(v): v for v in (a, B, N, P, Q, g1, g2, K0, t, s)}
parse = lambda x: sympify(str(x).replace('^', '**'), locals=loc)
stored_gens = [parse(x) for x in data['generators']]
cof = [parse(x) for x in data['cofactors']]
perturb = '--perturb' in sys.argv
if perturb:
    k = next(i for i, c in enumerate(cof) if c != 0)
    cof[k] = cof[k] + 1   # must-fail control: one cofactor changed by 1
    print('control: cofactor %d increased by 1' % (k + 1))

print('field: QQ; number of coefficient equations:', len(eqs), '; number of generators:', len(gens))
for k, gp in enumerate(gens, 1):
    print('generator %d: %s' % (k, gp))
same = len(stored_gens) == len(gens) and all(expand(x - y) == 0 for x, y in zip(stored_gens, gens))
print('generators in the data file equal the rebuilt ones (in this order):', same)
total = expand(sum(h * g for h, g in zip(cof, gens)))
print('number of cofactors:', len(cof), '; nonzero cofactors:', sum(1 for h in cof if h != 0))
print('sum_i h_i g_i - 1 =', expand(total - 1))
print('sum_i h_i g_i =', total)
ok = same and len(cof) == len(gens) == 21 and expand(total - 1) == S.Zero
verdict = 'AGREES' if ok else 'DIFFERS'
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
if not perturb:
    out = {'verdict': verdict, 'identity': 'sum_i h_i g_i = 1', 'n_generators': len(gens), 'n_equations': len(eqs),
           'generators': [str(x) for x in gens], 'cofactor_file_sha256': hashlib.sha256(raw).hexdigest(),
           'sum_minus_one': str(expand(total - 1)), 'python': sys.version, 'sympy': sympy.__version__,
           'platform': platform.platform()}
    with open(os.path.join(here, 'groebner_certificate.json'), 'w', encoding='utf-8') as fh:
        json.dump(out, fh, indent=1, sort_keys=True)
        fh.write('\n')
sys.exit(0 if ok else 1)
