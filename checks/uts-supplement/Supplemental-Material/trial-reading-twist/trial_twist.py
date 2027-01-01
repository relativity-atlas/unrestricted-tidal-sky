"""The trial reading and the imaginary twist on the charged accelerating chart.

Paper 'The Unrestricted Tidal Sky'. Appendix "An aligned
matter comparison", paragraph on acceleration:
  dK_trial = -Im omega(Z_s) + q^2 (T_PD - 1) d|s|^(-2),
  d Im omega(Z_s) = q^2 dT_PD ^ d|s|^(-2) = 4 alpha_PD q^2 (r^2 - y^2)/(r^2 + y^2)^2 dr ^ dy.

The metric of the chart is written neither in the paper nor in the definition used below. The script uses instead
the chiral balance relation between N_s = g(Z_s, Z_s), the twist omega(Z_s) and Psi_2, which holds on this chart,
to express omega(Z_s) through N_s; N_s is kept as an ARBITRARY smooth complex function of (r, y) (real part N1,
imaginary part N2). Both lines of the display are then exact identities in r, y, alpha_PD, q, mu_C, Lambda and the
functions N1, N2. All scalars depend on (r, y) only, so one-forms are written by their dr and dy components.
Exact symbolic arithmetic.
Real parts of the N-free expressions are taken as half the sum with the image under i -> -i (all symbols real) and
every zero test uses sympy.cancel on rational functions.
"""
import json
import os
import sys

import sympy
from sympy import Function, I, Rational, S, cancel, diff, symbols

r, y, al, q, lam, mu1, mu2 = symbols('r y alpha_PD q lambda_Lambda mu1 mu2', real=True)
N1 = Function('N1', real=True)(r, y)
N2 = Function('N2', real=True)(r, y)
muC = mu1 + I * mu2  # paper: "complex mass parameter $\mu_{\rm C}$"
# paper: "\Omega=1-\alpha_{\rm PD}ry,\quad s=(r+iy)/\Omega,\quad
#   T_{\rm PD}=(1+\alpha_{\rm PD}ry)/\Omega,\quad Z_s=\partial_{\tau_{\rm PD}}-i\alpha_{\rm PD}\partial_{\sigma_{\rm PD}},
#   \quad s^3\Psi_2=-\mu_{\rm C}+q^2T_{\rm PD}/\bar s,"
Om = 1 - al * r * y
s = (r + I * y) / Om
sb = (r - I * y) / Om
T = (1 + al * r * y) / Om
Psi2 = (-muC + q**2 * T / sb) / s**3
abs2 = r**2 / Om**2 + y**2 / Om**2  # |s|^2


def d(f):
    return [diff(f, r), diff(f, y)]


def cre(e):
    return cancel((e + e.subs(I, -I)) / 2)


def cim(e):
    return cancel((e - e.subs(I, -I)) / (2 * I))


# definition used: "Use the aligned spinor amplitude $s$, associated divergence $Z_s$,
#   and $N_s=g(Z_s,Z_s)$ in the same chirality." and
#   " -\ud N_s+i\omega(Z_s)=2s(\Psi_2+\Lambda/3)\ud s ."
# definition used: "With positive $\ud\tau\wedge\ud\sigma\wedge\ud r\wedge\ud y$
#   orientation, equation~\eqref{eq:chargedbalance} holds."
Ns = N1 + I * N2
ds = d(s)
omega = [sympy.expand(-I * (dn + 2 * s * (Psi2 + lam) * dsi)) for dn, dsi in zip(d(Ns), ds)]  # lam = Lambda/3
# The real and imaginary parts are taken by hand where N_s enters (N1, N2 and their derivatives are real):
#   i omega = dN_s + 2 s (Psi_2 + Lambda/3) ds, so Im omega = -Re(i omega) = -(dN1 + Re[2 s (Psi_2 + Lambda/3) ds]).
Im_omega = [-(dn1 + cre(2 * s * (Psi2 + lam) * dsi)) for dn1, dsi in zip(d(N1), ds)]
# paper (eq. carter): "\dd\!\left[g(V,V)+2\Real(\mu_{\rm C}/s)-q^2/|s|^2 +(\Lambda/3)\Real(s^2)\right]=0"
# paper: "Continuing the bracket of~\eqref{eq:carter} with $\Real g(Z_s,Z_s)$ in place of $g(V,V)$ defines
#   only a trial reading $K_{\rm trial}$"
K_trial = N1 + 2 * cre(muC / s) - q**2 / abs2 + lam * cre(s**2)
dK = d(K_trial)
# paper: "\dd K_{\rm trial}&=-\Imag\omega(Z_s)+q^2(T_{\rm PD}-1)\dd|s|^{-2},"
line1_rhs = [-w + q**2 * (T - 1) * g_ for w, g_ in zip(Im_omega, d(1 / abs2))]
line1_diff = [cancel(a - b) for a, b in zip(dK, line1_rhs)]
# exterior derivative of a one-form A_r dr + A_y dy: (d_r A_y - d_y A_r) dr ^ dy
dIm_omega = cancel(diff(Im_omega[1], r) - diff(Im_omega[0], y))
# paper: "\dd\Imag\omega(Z_s)&=q^2\dd T_{\rm PD}\wedge\dd|s|^{-2}
#   =\frac{4\alpha_{\rm PD}q^2(r^2-y^2)}{(r^2+y^2)^2}\dd r\wedge\dd y."
mid = cancel(q**2 * (diff(T, r) * diff(1 / abs2, y) - diff(T, y) * diff(1 / abs2, r)))
last = 4 * al * q**2 * (r**2 - y**2) / (r**2 + y**2)**2
ok1 = all(x == S.Zero for x in line1_diff)
ok2a = cancel(dIm_omega - mid) == S.Zero
ok2b = cancel(mid - last) == S.Zero
verdict = 'AGREES' if (ok1 and ok2a and ok2b) else 'DIFFERS'
computed = {'line1_dK_minus_rhs_dr_dy': [str(x) for x in line1_diff], 'd_Im_omega_dr_dy': str(dIm_omega),
            'q2_dT_wedge_d_abs_s_inv2_dr_dy': str(mid)}
manuscript = {'line1_dK_minus_rhs_dr_dy': ['0', '0'], 'd_Im_omega_dr_dy': str(last),
              'q2_dT_wedge_d_abs_s_inv2_dr_dy': str(last)}
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(manuscript, sort_keys=True))
print('line 1', 'AGREES' if ok1 else 'DIFFERS')
print('line 2 first equality', 'AGREES' if ok2a else 'DIFFERS')
print('line 2 second equality', 'AGREES' if ok2b else 'DIFFERS')
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'trial_twist.json'), 'w', encoding='utf-8') as fh:
    json.dump({'computed': computed, 'manuscript': manuscript, 'verdict': verdict, 'python': sys.version,
               'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
