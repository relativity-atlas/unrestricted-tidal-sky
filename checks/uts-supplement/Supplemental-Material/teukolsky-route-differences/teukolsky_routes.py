"""Signed differences between the eliminated Newman-Penrose Teukolsky expressions and the projected Weyl operator.

Paper 'The Unrestricted Tidal Sky'. Appendix passage
on the two derivations of the extreme wave equations:
  H_0 - (1/2) L^W_0 = (Psi_0/Psi_2) [lambda (Delta + mu - 4 gamma) - nu (deltabar + pi - 4 alpha)] + (3/2) b.b,
  H_4 - (1/2) L^W_4 = (Psi_4/Psi_2) [kappa (delta + 4 beta - tau) - sigma (D + 4 epsilon - rho)] + (3/2) b.b,
acting on a test component u, multipliers to the left of the derivatives.

The script works with formal jets: every spin coefficient, its conjugate, Psi_0, Psi_2, Psi_4 and the test component
u are independent symbols, and each directional derivative D, Delta, delta, deltabar of a symbol is a new symbol
(so second derivatives keep their order). Only the derivatives of Psi_2 are replaced, by the vacuum Bianchi
identities with Psi_1 = Psi_3 = 0. The two sides are then compared exactly as rational functions.
"""
import json
import os
import sys

import sympy
from sympy import Rational, S, Symbol, cancel, together

NAMES = ['kappa', 'sigma', 'rho', 'tau', 'nu', 'lam', 'mu', 'pi_', 'epsilon', 'gamma_', 'alpha', 'beta']
c = {k: Symbol(k) for k in NAMES}
cb = {k: Symbol(k + '_bar') for k in NAMES}
kap, sig, rho, tau, nu, lam, mu, pii, eps, gam, alp, bet = [c[k] for k in NAMES]
kapb, sigb, rhob, taub, nub, lamb, mub, piib, epsb, gamb, alpb, betb = [cb[k] for k in NAMES]
P0, P2, P4, u = Symbol('Psi0'), Symbol('Psi2'), Symbol('Psi4'), Symbol('u')


def J(X, s):
    """The jet symbol X(s): the directional derivative X of the symbol s."""
    return Symbol('%s(%s)' % (X, s.name))


# choice (stated; neither the paper nor the definitions used fix them): the derivatives of Psi_2 from the vacuum
#   Bianchi identities of Newman and Penrose (1962, eq. (4.5)) with Psi_1 = Psi_3 = 0:
#   D Psi_2 = 3 rho Psi_2 - lambda Psi_0,     delta Psi_2 = 3 tau Psi_2 - nu Psi_0,
#   Delta Psi_2 = -3 mu Psi_2 + sigma Psi_4,  deltabar Psi_2 = -3 pi Psi_2 + kappa Psi_4.
BIANCHI = {J('D', P2): 3 * rho * P2 - lam * P0, J('delta', P2): 3 * tau * P2 - nu * P0,
           J('Delta', P2): -3 * mu * P2 + sig * P4, J('deltabar', P2): -3 * pii * P2 + kap * P4}


def op(X, f):
    f = sympy.sympify(f)
    res = sum((sympy.diff(f, s) * J(X, s) for s in f.free_symbols), S.Zero)
    return sympy.expand(res).subs(BIANCHI)


# paper: "Write $b\cdot b=2(\kappa\nu-\lambda\sigma)$ for the complex bilinear square of
#   $b=(\lambda,-\sigma,\nu,-\kappa)$"
bb = 2 * (kap * nu - lam * sig)

# ---------------- upper extreme (i = 0)
# paper: "(\Delta+\mu-4\gamma)\Psi_0=3\Psi_2\sigma,\qquad" and
#   "(\bar\delta+\pi-4\alpha)\Psi_0=3\Psi_2\kappa ."
# paper: "let $T_i^{\rm NP}$ be the Teukolsky expression obtained by eliminating spin coefficients from the
#   vacuum Newman--Penrose Bianchi and Ricci identities, and put $H_i=\Psi_2T_i^{\rm NP}$"
# definition used: "The inner multiplier $\Psi_2^{-1}$ in the NP elimination must be
#   varied. Variation of its outer factor contributes $\dot\Psi_2T_i\Psi_i=0$."
# choice (stated): the elimination substitutes sigma = (Delta+mu-4gamma)Psi_0/(3Psi_2) and
#   kappa = (deltabar+pi-4alpha)Psi_0/(3Psi_2) into the Ricci identity of Newman and Penrose (1962, eq. (4.2b)),
#   (D - rho - rhobar - 3eps + epsbar) sigma - (delta - tau + pibar - alphabar - 3beta) kappa - Psi_0 = 0,
#   multiplied by 3 so that H_0 = Psi_2 T_0^NP has the principal part D Delta - delta deltabar.
X1 = op('Delta', u) + mu * u - 4 * gam * u
X2 = op('deltabar', u) + pii * u - 4 * alp * u
T0NP = (op('D', X1 / P2) - (rho + rhob + 3 * eps - epsb) * X1 / P2
        - (op('delta', X2 / P2) - (tau - piib + alpb + 3 * bet) * X2 / P2) - 3 * u)
H0 = P2 * T0NP
# paper: "normalized so that $\tfrac12L^{\rm W}_i=T_i^{\rm D}-\tfrac32b\cdot b$, where $T_i^{\rm D}$ is the
#   ordered Teukolsky expression with coefficients evaluated in the actual geometry"
# definition used: "Here $D_i^{\rm TD}$ is the usual ordered type-D expression,
#   including $-3\Psi_2$, evaluated using the actual spin coefficients."
# choice (stated): the usual ordered type-D expression is Teukolsky's (1973, eq. (2.12), vacuum)
#   T_0^D u = (D - 3eps + epsbar - 4rho - rhobar)(Delta - 4gamma + mu) u
#             - (delta + pibar - alphabar - 3beta - 4tau)(deltabar + pi - 4alpha) u - 3 Psi_2 u.
T0D = (op('D', X1) + (-3 * eps + epsb - 4 * rho - rhob) * X1
       - (op('delta', X2) + (piib - alpb - 3 * bet - 4 * tau) * X2) - 3 * P2 * u)
half_L0 = T0D - Rational(3, 2) * bb * u
lhs0 = H0 - half_L0
# paper: "H_0-\tfrac12L^{\rm W}_0&=\tfrac{\Psi_0}{\Psi_2}
#   [\lambda(\Delta+\mu-4\gamma)-\nu(\bar\delta+\pi-4\alpha)] +\tfrac32b\cdot b"
rhs0 = (P0 / P2) * (lam * X1 - nu * X2) + Rational(3, 2) * bb * u
diff0 = cancel(together(sympy.expand(lhs0 - rhs0)))

# ---------------- lower extreme (i = 4)
# definition used: "The lower row replaces $\Psi_0,\lambda\Delta-\nu\bar\delta$ by
#   $\Psi_4,\kappa\delta-\sigma D$. Its two inner Bianchi equations have right sides $-3\Psi_2\nu$ and
#   $-3\Psi_2\lambda$ in the order of \eqref{lower}."
# choice (stated): nu = -(delta+4beta-tau)Psi_4/(3Psi_2), lambda = -(D+4eps-rho)Psi_4/(3Psi_2) substituted into the
#   Ricci identity of Newman and Penrose (1962, eq. (4.2j)),
#   (Delta + mu + mubar + 3gamma - gammabar) lambda - (deltabar + 3alpha + betabar + pi - taubar) nu + Psi_4 = 0,
#   multiplied by -3 so that H_4 = Psi_2 T_4^NP has the principal part Delta D - deltabar delta.
Y4 = op('D', u) + 4 * eps * u - rho * u
Y3 = op('delta', u) + 4 * bet * u - tau * u
T4NP = (op('Delta', Y4 / P2) + (mu + mub + 3 * gam - gamb) * Y4 / P2
        - (op('deltabar', Y3 / P2) + (3 * alp + betb + pii - taub) * Y3 / P2) - 3 * u)
H4 = P2 * T4NP
# choice (stated): Teukolsky's ordered lower expression (1973, eq. (2.14), vacuum)
#   T_4^D u = (Delta + 3gamma - gammabar + 4mu + mubar)(D + 4eps - rho) u
#             - (deltabar - taubar + betabar + 3alpha + 4pi)(delta - tau + 4beta) u - 3 Psi_2 u.
T4D = (op('Delta', Y4) + (3 * gam - gamb + 4 * mu + mub) * Y4
       - (op('deltabar', Y3) + (-taub + betb + 3 * alp + 4 * pii) * Y3) - 3 * P2 * u)
half_L4 = T4D - Rational(3, 2) * bb * u
lhs4 = H4 - half_L4
# paper: "H_4-\tfrac12L^{\rm W}_4&=\tfrac{\Psi_4}{\Psi_2}
#   [\kappa(\delta+4\beta-\tau)-\sigma(D+4\epsilon-\rho)] +\tfrac32b\cdot b ."
rhs4 = (P4 / P2) * (kap * Y3 - sig * Y4) + Rational(3, 2) * bb * u
diff4 = cancel(together(sympy.expand(lhs4 - rhs4)))

verdict0 = 'AGREES' if diff0 == S.Zero else 'DIFFERS'
verdict4 = 'AGREES' if diff4 == S.Zero else 'DIFFERS'
verdict = 'AGREES' if (diff0 == S.Zero and diff4 == S.Zero) else 'DIFFERS'
computed = {'upper_difference_lhs_minus_rhs': str(diff0), 'lower_difference_lhs_minus_rhs': str(diff4),
            'upper_H0_minus_T0D_on_u': str(cancel(together(sympy.expand(H0 - T0D))))}
manuscript = {'upper': 'H_0 - L_0/2 = (Psi_0/Psi_2)[lambda(Delta+mu-4gamma) - nu(deltabar+pi-4alpha)] + (3/2) b.b',
              'lower': 'H_4 - L_4/2 = (Psi_4/Psi_2)[kappa(delta+4beta-tau) - sigma(D+4epsilon-rho)] + (3/2) b.b',
              'upper_difference_lhs_minus_rhs': '0', 'lower_difference_lhs_minus_rhs': '0'}
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(manuscript, sort_keys=True))
print('upper', verdict0)
print('lower', verdict4)
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'teukolsky_routes.json'), 'w', encoding='utf-8') as fh:
    json.dump({'computed': computed, 'manuscript': manuscript, 'verdicts': {'upper': verdict0, 'lower': verdict4},
               'verdict': verdict, 'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
