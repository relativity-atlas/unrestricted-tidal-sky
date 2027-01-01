r"""Shear difference of two formal first jets on a simple ray: -1/[2(1-e^2)(1+e^2)^2], tending to -1/2.

Paper 'The Unrestricted Tidal Sky', appendix "What calibrated sky derivatives can distinguish", subsection
"Simple rays with indistinguishable longitudinal slopes":
  "take Bianchi-compatible first jets with the same quartic $P=(z^2-e^2)(1-e^2z^2)$ and compare $T'=0$ with
   $T'=e(\bar z-z)$, $0<e<1$. [...] On the ray $z=e$, use the unit dyad $o'=(o+e\iota)/\sqrt{1+e^2}$,
   $\iota'=(\iota-eo)/\sqrt{1+e^2}$ centered on that ray [...] and define shear by $-g(m,\nabla_m l)$. The shear of
   the second sky minus that of the first is $-1/[2(1-e^2)(1+e^2)^2]$, tending to $-1/2$."
Definitions the script uses, all printed in the paper:
  sky coordinate: "let $z$ denote the direction of $o+z\iota$";
  quartic: "P(z)=\Psi_0+4\Psi_1z+6\Psi_2z^2+4\Psi_3z^3+\Psi_4z^4", the contraction of the Weyl spinor with o+z iota
    in all four slots (unweighted);
  first slope: "After removing the known affine and screen weights the three angular polynomials have bidegrees
    (4,0), (5,1), (6,2)", so T' is the contraction of a spinor with five unprimed and one primed slot with
    o+z iota (five times) and its conjugate (once);
  shear: "Differentiating P(x,z(x))=0 [...] gives l(z)=-T'(0,0)/P_z(0), m(z)=-\partial_{\bar z}T'(0,0)/P_z(0)
    [...] the signed shear $-g(m,\nabla_mL)$ equals $m(z)$", with the sky coordinate centered at the simple root.
Two routes: (A) the Moebius change of sky coordinate with the homogeneity weights of bidegrees (4,0) and (5,1);
(B) direct substitution of the new dyad into the homogeneous forms in two-spinor components. Exact arithmetic.
Option --mutate: a must-fail control that replaces the paper's d/d(zbar) in the shear formula by d/dz.
"""
import json
import os
import sys

import sympy
from sympy import Rational, S, diff, limit, simplify, sqrt, symbols

MUTATE = '--mutate' in sys.argv[1:]
e = symbols('e', positive=True)                 # 0 < e < 1
z, zb = symbols('z zbar')                       # sky coordinate and its conjugate, independent symbols
w, wb = symbols('w wbar')                       # new sky coordinate z' centered on the ray z = e
a0, a1, c0, c1 = symbols('a0 a1 c0 c1')         # unprimed spinor components (a0, a1), conjugate (c0, c1)

# paper: "P=(z^2-e^2)(1-e^2z^2)", "compare T'=0 with T'=e(\bar z-z)"
P = (z**2 - e**2) * (1 - e**2 * z**2)
T1 = {'first': S.Zero, 'second': e * (zb - z)}
s = sqrt(1 + e**2)


def shear(Pnew, Tnew):
    """paper: m(z) = -d_{zbar} T'(0,0) / P_z(0) in the sky coordinate centered at the root."""
    num = diff(Tnew, wb) if not MUTATE else diff(Tnew, w)   # plant: d/dz instead of the paper's d/dzbar
    return simplify(-num.subs({w: 0, wb: 0}) / diff(Pnew, w).subs(w, 0))


# ---------- route A: Moebius change of the sky coordinate
# o + z iota = ((1 + z e) o' + (z - e) iota') / s  (from o = (o' - e iota')/s, iota = (e o' + iota')/s),
# so z' = (z - e)/(1 + z e) and o + z iota = ((1 + z e)/s) (o' + z' iota').
z_of_w = (w + e) / (1 - e * w)
zb_of_wb = (wb + e) / (1 - e * wb)
fac = (1 + z_of_w * e) / s           # unprimed factor; e is real, so the primed factor is its conjugate
facb = (1 + zb_of_wb * e) / s
PA = simplify(P.subs(z, z_of_w) / fac**4)                        # bidegree (4,0)
TA = {k: simplify(v.subs({z: z_of_w, zb: zb_of_wb}) / (fac**5 * facb)) for k, v in T1.items()}   # bidegree (5,1)

# ---------- route B: homogeneous forms in two-spinor components, new dyad substituted
# components on (o, iota): o' = (1, e)/s, iota' = (-e, 1)/s; alpha = b0 o' + b1 iota'.
Phom = simplify(a0**4 * P.subs(z, a1 / a0))
Thom = {k: simplify(a0**5 * c0 * v.subs({z: a1 / a0, zb: c1 / c0})) for k, v in T1.items()}
sub_new = {a0: (1 - e * w) / s, a1: (e + w) / s, c0: (1 - e * wb) / s, c1: (e + wb) / s}   # b0 = 1, b1 = z'
PB = simplify(Phom.subs(sub_new, simultaneous=True))
TB = {k: simplify(v.subs(sub_new, simultaneous=True)) for k, v in Thom.items()}

checks = {
    'dyad_normalized_o_prime_iota_prime': simplify((1 * 1 - e * (-e)) / s**2) == 1,     # o'_A iota'^A = 1
    'routes_A_B_agree_P': simplify(PA - PB) == 0,
    'routes_A_B_agree_T': all(simplify(TA[k] - TB[k]) == 0 for k in T1),
    'ray_is_a_simple_root_in_new_coordinate': PA.subs(w, 0) == 0 and simplify(diff(PA, w).subs(w, 0)) != 0,
    'four_on_axis_slopes_agree': all(simplify(T1['second'].subs({z: r0, zb: r0})) == 0 for r0 in (e, -e, 1 / e, -1 / e)),
}
shA = {k: shear(PA, TA[k]) for k in T1}
shB = {k: shear(PB, TB[k]) for k in T1}
diffA = simplify(shA['second'] - shA['first'])
diffB = simplify(shB['second'] - shB['first'])
lim = limit(diffA, e, 0)
# paper: "The shear of the second sky minus that of the first is $-1/[2(1-e^2)(1+e^2)^2]$, tending to $-1/2$."
printed = -1 / (2 * (1 - e**2) * (1 + e**2)**2)
printed_limit = Rational(-1, 2)
ok = (simplify(diffA - printed) == 0 and simplify(diffB - printed) == 0 and simplify(lim - printed_limit) == 0
      and all(checks.values()))
verdict = 'AGREES' if ok else 'DIFFERS'
computed = {'P_z_prime_at_ray': str(simplify(diff(PA, w).subs(w, 0))),
            'shear_first_sky': str(shA['first']), 'shear_second_sky': str(shA['second']),
            'shear_difference_route_A': str(diffA), 'shear_difference_route_B': str(diffB),
            'limit_e_to_0': str(lim), 'checks': {k: bool(v) for k, v in checks.items()}}
paper = {'shear_difference': '-1/(2*(1 - e**2)*(1 + e**2)**2)', 'limit_e_to_0': '-1/2'}
inputs = {'P': str(P), "T'_first": '0', "T'_second": str(T1['second']), 'ray': 'z = e',
          'new_dyad': "o' = (o + e iota)/sqrt(1+e^2), iota' = (iota - e o)/sqrt(1+e^2)",
          'mutate': MUTATE}
print('inputs:', json.dumps(inputs, sort_keys=True))
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(paper, sort_keys=True))
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
name = 'sky_shear_difference_mutated.json' if MUTATE else 'sky_shear_difference.json'
with open(os.path.join(here, name), 'w', encoding='utf-8') as fh:
    json.dump({'inputs': inputs, 'computed': computed, 'manuscript': paper, 'verdict': verdict,
               'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
sys.exit(0 if verdict == 'AGREES' else 1)
