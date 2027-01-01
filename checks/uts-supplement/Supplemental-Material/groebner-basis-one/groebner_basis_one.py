"""An exact elimination over the rationals whose ideal has Groebner basis one.

Paper 'The Unrestricted Tidal Sky'. Appendix passage
on acceleration: "an exact elimination over the rationals, whose ideal has Gr\"obner basis one" ... "(the
ideal combines the coefficient equations of constancy with auxiliary variables imposing a nonzero acceleration and a
nonzero cube-root factor; two independent engines agree)".

The script writes the ideal out in full and computes its reduced Groebner basis:
  - field: the rationals QQ; variables, in this order: t, s, a, B, N, P, Q, g1, g2, K0; monomial order: grevlex;
  - generators: every nonzero coefficient, as a polynomial in (W, X), of Re E - K0 m^4 Z F^2 (the coefficient
    equations of constancy of the reading, K0 its constant value), the relation B P + 2 Re(gamma^3) = 0, and the two
    auxiliary equations t a - 1 = 0 (nonzero acceleration a) and s (g1^2 + g2^2) - 1 = 0 (nonzero cube-root factor
    gamma = g1 + i g2).
The polynomials are rebuilt here from their definitions (all symbols real; the real part of a polynomial with the
imaginary unit written explicitly is half the sum with its image under i -> -i). Exact arithmetic throughout.
"""
import json
import os
import sys

import sympy
from sympy import I, Poly, QQ, S, expand, groebner, symbols

a, B, N, P, Q, g1, g2, K0, W, X, t, s = symbols('a B N P Q g1 g2 K0 W X t s')
# definitions (rebuilt from their definitions):
gam = g1 + I * g2
gamb = g1 - I * g2
m4 = (g1**2 + g2**2)**2
P1 = expand(((g1 + I * g2)**3 - (g1 - I * g2)**3) / I)  # 2 Im(gamma^3)
ReG3 = expand(((g1 + I * g2)**3 + (g1 - I * g2)**3) / 2)  # Re(gamma^3)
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
order_vars = (t, s, a, B, N, P, Q, g1, g2, K0)
G = groebner(gens, *order_vars, order='grevlex', domain=QQ)
basis = [expand(b) for b in G.exprs]
basis_is_one = (len(basis) == 1 and basis[0] - 1 == S.Zero)

# the recorded values (of the reference computation): "n_equations": 18, "basis_head": ["1"],
#   "basis_len": 1, "P1": "6*g1**2*g2 - 2*g2**3", "rel": "B*P + 2*g1**3 - 6*g1*g2**2"
rec_P1 = 6 * g1**2 * g2 - 2 * g2**3
rec_rel = B * P + 2 * g1**3 - 6 * g1 * g2**2
checks = {'basis_is_one': basis_is_one, 'n_equations_18': len(eqs) == 18,
          'P1_as_recorded': expand(P1 - rec_P1) == S.Zero, 'rel_as_recorded': expand(rel - rec_rel) == S.Zero}
verdict = 'AGREES' if all(checks.values()) else 'DIFFERS'
print('field: QQ; variable order:', ', '.join(str(v) for v in order_vars), '; monomial order: grevlex')
print('number of coefficient equations:', len(eqs))
for k, gpol in enumerate(gens, 1):
    print('generator %d: %s' % (k, gpol))
print('reduced Groebner basis:', [str(b) for b in basis])
print('manuscript: Groebner basis one; recorded value: basis [1] with 18 coefficient equations')
for k in sorted(checks):
    print(k, checks[k])
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
computed = {'basis': [str(b) for b in basis], 'n_equations': len(eqs), 'generators': [str(gp) for gp in gens],
            'variable_order': [str(v) for v in order_vars], 'monomial_order': 'grevlex', 'field': 'QQ',
            'checks': checks}
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'groebner_basis_one.json'), 'w', encoding='utf-8') as fh:
    json.dump({'computed': computed, 'manuscript': 'Groebner basis one', 'recorded': {'basis': ['1'], 'n_equations': 18},
               'verdict': verdict, 'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
