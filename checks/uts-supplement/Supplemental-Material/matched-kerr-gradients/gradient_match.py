"""Two type-D geometries with the same curvature coordinate w = 4 + i/4 and the same gradient products.

Paper, appendix "Which type-D geometries pass the two tests?", subsection "The two-coordinate family
and its principal planes": a member of the non-accelerating vacuum Plebanski-Demianski family (the
plane-exchanged example) and a Kerr event share w and all three scalar products of the gradients of
Re w and Im w. This script computes w and the three products in both geometries from the formulas the
paper states and compares them with the stated values. Exact rational arithmetic throughout.
"""
import json
import os
import sys

import sympy
from sympy import I, Rational, S, cos, im, re, simplify, solve, symbols

r, p, th = symbols('r p theta', real=True)

# ---------------------------------------------------------------- plane-exchanged example
# paper: "Write $w=c(r+ip)$ with $c^{-3}=m_0+i n_0$. The radial and angular terms of the inverse
#         metric are $-Q/(r^2+p^2)$ and $-P/(r^2+p^2)$, where Q=k_0-2m_0 r+\varepsilon r^2,
#         P=k_0+2n_0 p-\varepsilon p^2 ."
# paper: "For the plane-exchanged example let $m_0=0$, $n_0=1$, $c=i$, $\varepsilon=-1$, and $k_0=1/4$."
m0, n0, c, eps, k0 = S.Zero, S.One, I, -S.One, Rational(1, 4)
assert simplify(c**-3 - (m0 + I * n0)) == S.Zero  # c^{-3} = m0 + i n0 holds for c = i
w_pd = c * (r + I * p)
Q = k0 - 2 * m0 * r + eps * r**2
P = k0 + 2 * n0 * p - eps * p**2
g_rr = -Q / (r**2 + p**2)
g_pp = -P / (r**2 + p**2)
# the event: w = 4 + i/4 (paper: "At $w=4+i/4$ ...")
w_target = 4 + I / 4
sol = solve([re(w_pd) - re(w_target), im(w_pd) - im(w_target)], [r, p], dict=True)
assert len(sol) == 1
ev_pd = sol[0]
Rw, Iw = re(w_pd), im(w_pd)


def prod_pd(f1, f2):
    # inverse metric restricted to the (r,p) plane is diagonal: radial and angular terms only
    return g_rr * f1.diff(r) * f2.diff(r) + g_pp * f1.diff(p) * f2.diff(p)


pd_vals = [simplify(w_pd.subs(ev_pd)),
           simplify(prod_pd(Rw, Rw).subs(ev_pd)),
           simplify(prod_pd(Iw, Iw).subs(ev_pd)),
           simplify(prod_pd(Rw, Iw).subs(ev_pd))]

# ---------------------------------------------------------------- matched Kerr event
# paper: "w=\left(-\frac1{\Psi_2}\right)^{1/3}=\frac{r-ia\cos\theta}{M^{1/3}}" and "Set $\Sigma=r^2+a^2\cos^2\theta$."
# paper: "Write $\Delta_r=r^2-2Mr+a^2$ ... In Boyer--Lindquist coordinates $g^{rr}=-\Delta_r/\Sigma$ and
#         $g^{\theta\theta}=-1/\Sigma$."
# paper: "with $M=1$, $a^2=1/4$, $r=4$ and $\cos\theta=-1/2$ on Kerr"
# choice: a = +1/2 (the paper gives a^2 = 1/4; the positive root is the one for which w = 4 + i/4).
M, a = S.One, Rational(1, 2)
w_k = (r - I * a * cos(th)) / M**Rational(1, 3)
Sigma = r**2 + a**2 * cos(th)**2
Delta_r = r**2 - 2 * M * r + a**2
gk_rr = -Delta_r / Sigma
gk_tt = -1 / Sigma
ev_k = {r: 4, th: 2 * sympy.pi / 3}  # cos(theta) = -1/2
assert simplify(cos(th).subs(ev_k) + Rational(1, 2)) == S.Zero
Rk, Ik = re(w_k), im(w_k)


def prod_k(f1, f2):
    return gk_rr * f1.diff(r) * f2.diff(r) + gk_tt * f1.diff(th) * f2.diff(th)


k_vals = [simplify(w_k.subs(ev_k)),
          simplify(prod_k(Rk, Rk).subs(ev_k)),
          simplify(prod_k(Ik, Ik).subs(ev_k)),
          simplify(prod_k(Rk, Ik).subs(ev_k))]

# ---------------------------------------------------------------- the paper's values
# paper: "both geometries have $w=4+i/4$, squared gradients $-132/257$ of $\Real w$ and $-3/257$ of
#         $\Imag w$, and zero mixed product."
manuscript = [4 + I / 4, Rational(-132, 257), Rational(-3, 257), S.Zero]
labels = ['w', 'grad Re w squared', 'grad Im w squared', 'mixed product']

checks = [simplify(x - y) == S.Zero for x, y in zip(pd_vals, manuscript)]
checks += [simplify(x - y) == S.Zero for x, y in zip(k_vals, manuscript)]
verdict = 'AGREES' if all(checks) else 'DIFFERS'

computed = {'plane_exchanged': dict(zip(labels, [str(v) for v in pd_vals])),
            'kerr': dict(zip(labels, [str(v) for v in k_vals])),
            'plane_exchanged_event': {'r': str(ev_pd[r]), 'p': str(ev_pd[p])}}
paper = dict(zip(labels, [str(v) for v in manuscript]))
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(paper, sort_keys=True))
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'gradient_match.json'), 'w', encoding='utf-8') as fh:
    json.dump({'computed': computed, 'manuscript': paper, 'verdict': verdict,
               'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
