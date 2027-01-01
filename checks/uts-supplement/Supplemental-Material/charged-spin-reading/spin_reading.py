"""The spin reading on the charged (A)dS Carter branch: J = -|w|^2 (grad v)^2 + K v^2 + lambda v^4 = a^2 M^(-4/3).

Paper, appendix "An aligned matter comparison". On the positive-mass, NUT-free Kerr-Newman-(A)dS branch with
s = r + i y, w = s/M^(1/3), the metric polynomials Q_C, P_C, g(V,V) = (Q_C - P_C)/Sigma and the boxed reading
K = g(Z_w,Z_w) + 2 Re(1/w) - 2 Phi_11 |w|^2 + (R/12) Re(w^2), the script computes K and then
J = -|w|^2 (grad v)^2 + K v^2 + lambda_Lambda v^4 with v = Im w. Exact symbolic arithmetic.
"""
import json
import os
import sys

import sympy
from sympy import I, Poly, Rational, S, simplify, symbols

r, y = symbols('r y', real=True)
M, a = symbols('M a', positive=True)
q, lam, kC, epsC = symbols('q lambda_Lambda k_C epsilon_C', real=True)
# paper: "choose the canonical spinor coordinate \(s=r+iy\)" and "$\widehat\Psi_2=-M/s^3$ and $w=s/M^{1/3}$"
s = r + I * y
Mc = M**Rational(1, 3)
w = s / Mc
# paper: "With $\Sigma=r^2+y^2$ the metric polynomials $Q_{\rm C}=k_{\rm C}+q^2-2Mr+\epsilon_{\rm C}r^2-\lambda_\Lambda r^4$
#         and $P_{\rm C}=k_{\rm C}-\epsilon_{\rm C}y^2-\lambda_\Lambda y^4$ ... give $g(V,V)=(Q_{\rm C}-P_{\rm C})/\Sigma$."
Sig = r**2 + y**2
QC = kC + q**2 - 2 * M * r + epsC * r**2 - lam * r**4
PC = kC - epsC * y**2 - lam * y**4
# paper: "The standard angular polynomial $P_{\rm C}=(a^2-y^2)(1+\lambda_\Lambda y^2)$ fixes ..."
std = sympy.expand((a**2 - y**2) * (1 + lam * y**2))
coef = sympy.solve(Poly(sympy.expand(PC - std), y).all_coeffs(), [kC, epsC], dict=True)
assert len(coef) == 1
QC, PC = sympy.expand(QC.subs(coef[0])), sympy.expand(PC.subs(coef[0]))
# paper: "With the correspondingly scaled real divergence $Z_w=M^{-1/3}V$" -> g(Z_w,Z_w) = g(V,V)/M^(2/3)
gZZ = (QC - PC) / Sig / Mc**2
# paper: "$2\Phi_{11}=q^2/|s|^4$", "$\lambda_\Lambda=\Lambda/3$, let $R=4\Lambda$ be the scalar curvature"
twoPhi11 = q**2 / Sig**2
R = 4 * (3 * lam)
# paper eq. (KNintegral): "\mathcal K_{\Lambda,\mathrm{EM}}=g(Z_w,Z_w)+2\Real(1/w)-2\Phi_{11}|w|^2+\frac{R}{12}\Real(w^2)"
absw2 = Sig / Mc**2
K = simplify(gZZ + 2 * sympy.re(sympy.expand(1 / w)) - twoPhi11 * absw2 + R / 12 * sympy.re(sympy.expand(w**2)))
K_paper = (1 - lam * a**2) / Mc**2  # paper: "\mathcal K_{\Lambda,\mathrm{EM}}=M^{-2/3}(1-\lambda_\Lambda a^2)"
K_ok = simplify(K - K_paper) == S.Zero
# choice: the angular inverse-metric entry g^{yy} = -P_C/Sigma, as the paper states for the two-coordinate
#         family ("The radial and angular terms of the inverse metric are $-Q/(r^2+p^2)$ and $-P/(r^2+p^2)$"),
#         carried over to this chart with its metric polynomial P_C and Sigma = r^2 + y^2.
gyy = -PC / Sig
v = sympy.im(sympy.expand(w))
assert simplify(v - y / Mc) == S.Zero
grad_v_sq = gyy * sympy.diff(v, y)**2  # v depends on y only
# paper: "put $v=\Imag w$, $K=\mathcal K_{\Lambda,\mathrm{EM}}$ and \[ J=-|w|^2(\nabla v)^2+Kv^2+\lambda_\Lambda v^4=a^2M^{-4/3}. \]"
J = simplify(-absw2 * grad_v_sq + K * v**2 + lam * v**4)
J_paper = a**2 / M**Rational(4, 3)
ok = simplify(J - J_paper) == S.Zero and K_ok
verdict = 'AGREES' if ok else 'DIFFERS'
computed = {'J': str(J), 'K': str(K), 'k_C_eps_C': {str(k_): str(v_) for k_, v_ in coef[0].items()},
            'K_matches_stated': bool(K_ok)}
paper = {'J': str(J_paper), 'K': str(K_paper)}
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(paper, sort_keys=True))
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'spin_reading.json'), 'w', encoding='utf-8') as fh:
    json.dump({'computed': computed, 'manuscript': paper, 'verdict': verdict,
               'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
