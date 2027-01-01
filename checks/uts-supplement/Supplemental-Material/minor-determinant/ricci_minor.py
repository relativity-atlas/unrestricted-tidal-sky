"""The 13 x 13 minor of the linearized Ricci identities: determinant (zeta^2 - 9)^7 / (2^8 3^10 zeta^4).

Paper, appendix "Connection freedom and the optical rate". In the symmetric transverse frame the spin
coefficients are written through b = (lambda, -sigma, nu, -kappa), A = (rho, -mu, tau, -pi) and
C = (eps, -gamma, beta, -alpha) (slots l, n, m, mbar), with 3A = d log Psi_2 + zeta b and
4C = A - d log Psi_0 - 3 b/zeta. Holding the metric, frame, Psi_2, Psi_0, their gradients and Hessians and
b fixed, the linear part of the eighteen Newman-Penrose Ricci identities in the sixteen unknowns
u_ac = e_a(b_c) is a matrix M(zeta). The script builds M(zeta), its rank, the three zeta-independent
two-forms in its kernel, and the stated 13 x 13 minor and its determinant. Exact arithmetic over Q(zeta).
"""
import json
import os
import sys

import sympy
from sympy import Matrix, Rational, S, factor, simplify, symbols

zeta = symbols('zeta')
slots = ['l', 'n', 'm', 'mb']
ops = {'D': 'l', 'Delta': 'n', 'delta': 'm', 'deltabar': 'mb'}  # D, Delta, delta, deltabar along l, n, m, mbar
cols = [(a, c) for a in slots for c in slots]  # unknowns u_ac = e_a(b_c)
# paper eq. (b): "b=(\lambda,-\sigma,\nu,-\kappa)_{(l,n,m,\bar m)}"
# paper: "Group the remaining coefficients as \(A=(\rho,-\mu,\tau,-\pi)\) and \(C=(\epsilon,-\gamma,\beta,-\alpha)\),
#         using the slots in \eqref{eq:b}. The eight Bianchi rows give 3A=\dd\log\Psi_2+\zeta b,\qquad
#         4C=A-\dd\log\Psi_0-3b/\zeta ."
# So, at fixed scalar two-jets and b, the part of e_a(X) linear in u is:
#   b-type   X = sign * b_c          -> sign * u_ac
#   A-type   X = sign * A_c          -> sign * (zeta/3) u_ac
#   C-type   X = sign * C_c          -> sign * (zeta/12 - 3/(4 zeta)) u_ac
cA = zeta / 3
cC = zeta / 12 - Rational(3, 4) / zeta
spin = {
    'lam': (1, 'l', S.One), 'sigma': (-1, 'n', S.One), 'nu': (1, 'm', S.One), 'kappa': (-1, 'mb', S.One),
    'rho': (1, 'l', cA), 'mu': (-1, 'n', cA), 'tau': (1, 'm', cA), 'pi': (-1, 'mb', cA),
    'eps': (1, 'l', cC), 'gamma': (-1, 'n', cC), 'beta': (1, 'm', cC), 'alpha': (-1, 'mb', cC),
}


def lin(op, coeff):
    sign, c, factor_ = spin[coeff]
    v = [S.Zero] * 16
    v[cols.index((ops[op], c))] = sign * factor_
    return v


# choice: the eighteen Ricci identities and their labels (a)-(r) as in Newman and Penrose (1962), eq. (4.2)
# (the paper cites \cite{np1962} for "the eighteen complex Newman--Penrose Ricci identities"); only the
# derivative terms on the left carry u, the right-hand sides are algebraic in the fixed data.
rows = {
    'a': (('D', 'rho'), ('deltabar', 'kappa')),
    'b': (('D', 'sigma'), ('delta', 'kappa')),
    'c': (('D', 'tau'), ('Delta', 'kappa')),
    'd': (('D', 'alpha'), ('deltabar', 'eps')),
    'e': (('D', 'beta'), ('delta', 'eps')),
    'f': (('D', 'gamma'), ('Delta', 'eps')),
    'g': (('D', 'lam'), ('deltabar', 'pi')),
    'h': (('D', 'mu'), ('delta', 'pi')),
    'i': (('D', 'nu'), ('Delta', 'pi')),
    'j': (('Delta', 'lam'), ('deltabar', 'nu')),
    'k': (('delta', 'rho'), ('deltabar', 'sigma')),
    'l': (('delta', 'alpha'), ('deltabar', 'beta')),
    'm': (('delta', 'lam'), ('deltabar', 'mu')),
    'n': (('delta', 'nu'), ('Delta', 'mu')),
    'o': (('delta', 'gamma'), ('Delta', 'beta')),
    'p': (('delta', 'tau'), ('Delta', 'sigma')),
    'q': (('Delta', 'rho'), ('deltabar', 'tau')),
    'r': (('Delta', 'alpha'), ('deltabar', 'gamma')),
}
labels = sorted(rows)
Mz = Matrix([[x - y for x, y in zip(lin(*rows[k][0]), lin(*rows[k][1]))] for k in labels])
rank = Mz.rank(simplify=True)
# paper: "the three $\zeta$-independent two-forms $\theta^l\wedge\theta^n+\theta^m\wedge\theta^{\bar m}$,
#         $\theta^l\wedge\theta^{\bar m}$ and $\theta^n\wedge\theta^m$ are annihilated by $M(\zeta)$"


def twoform(pairs_):
    v = [S.Zero] * 16
    for (a, c) in pairs_:
        v[cols.index((a, c))] += 1
        v[cols.index((c, a))] -= 1
    return Matrix(v)


kern = [twoform([('l', 'n'), ('m', 'mb')]), twoform([('l', 'mb')]), twoform([('n', 'm')])]
kern_ok = all(simplify(x) == S.Zero for k_ in kern for x in (Mz * k_))
# paper: "the $13\times13$ minor on the Ricci rows (a)--(g), (i), (j), (k), (n), (o), (p) and the unknowns
#         $u_{ac}$ with $(a,c)$ in $(l,l)$, $(l,n)$, $(l,m)$, $(l,\bar m)$, $(n,l)$, $(n,n)$, $(n,m)$, $(n,\bar m)$,
#         $(m,l)$, $(m,m)$, $(m,\bar m)$, $(\bar m,n)$, $(\bar m,\bar m)$ has determinant
#         $(\zeta^2-9)^7/(2^8\,3^{10}\zeta^4)\ne0$."
minor_rows = ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'i', 'j', 'k', 'n', 'o', 'p']
minor_cols = [('l', 'l'), ('l', 'n'), ('l', 'm'), ('l', 'mb'), ('n', 'l'), ('n', 'n'), ('n', 'm'), ('n', 'mb'),
              ('m', 'l'), ('m', 'm'), ('m', 'mb'), ('mb', 'n'), ('mb', 'mb')]
Mm = Matrix([[Mz[labels.index(rw), cols.index(cl)] for cl in minor_cols] for rw in minor_rows])
det = factor(simplify(Mm.det()))
det_paper = (zeta**2 - 9)**7 / (2**8 * 3**10 * zeta**4)
ok = simplify(det - det_paper) == S.Zero and rank == 13 and kern_ok
verdict = 'AGREES' if ok else 'DIFFERS'
computed = {'minor_det': str(det), 'rank_M': int(rank), 'three_two_forms_in_kernel': bool(kern_ok),
            'det_ratio_to_paper': str(factor(simplify(det / det_paper)))}
paper = {'minor_det': str(det_paper), 'rank_M': 13}
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(paper, sort_keys=True))
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'ricci_minor.json'), 'w', encoding='utf-8') as fh:
    json.dump({'computed': computed, 'manuscript': paper, 'verdict': verdict,
               'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
