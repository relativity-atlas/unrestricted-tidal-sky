r"""The lower-order remainder of the Gowdy source at the marked event: exactly -(9/8) N^(-m) for m = 2, 3.

Paper 'The Unrestricted Tidal Sky', appendix "Wave-source recovery and limitations of extreme-only evolution",
subsections "Eliminating the varied frame", "A regional source estimate" and "An exact vacuum test at the
regularity threshold":
  "\src(1,0)=N^{2-m}+O(N^{1-m})\quad (a=1)." "With this operator the remainder at the marked event is exactly
   $-\tfrac98N^{-m}$ for $m=2,3$."
Definitions used, all quoted from those subsections:
  metric (signature -+++): "ds^2=e^{2B}(-\dd t^2+a^2\dd x^2)+t(e^P\dd y^2+e^{-P}\dd z^2)";
  "P=N^{-m-2} f(t;a)\cos Nx,\quad f''+f'/t+(N/a)^2 f=0,\qquad f(1)=1,\quad f'(1)=0";
  "B_t=-1/(4t)+t(P_t^2+a^{-2}P_x^2)/4,\qquad B_x=tP_tP_x/2,\qquad B(1,x)=0";
  "Its two real null legs are $e^{-B}(\partial_t\pm a^{-1}\partial_x)/\sqrt2$"; the screen leg is the usual one,
    m = (e^{-P/2} d_y + i e^{P/2} d_z)/sqrt(2t) (as in the polarized Gowdy subsection of the wave appendix);
  "We use $R^a{}_{bcd}=\partial_c\Gamma^a_{db}-\partial_d\Gamma^a_{cb}+\cdots$ and the positive raw contractions
    $U_+=C(l,m,l,m)$, $U_-=C(n,\bar m,n,\bar m)$"; "Reversing the signature [...] the scalars of that section are
    $\Psi_0=U_+$ and $\Psi_4=U_-$";
  the operator: "(D-\rho-\bar\rho-3\epsilon+\bar\epsilon)\sigma-(\delta-\tau+\bar\pi-\bar\alpha-3\beta)\kappa=U",
    "substitute $\kappa=(\bar\delta+\pi-4\alpha)U/(3\Psi_2)$ and $\sigma=(\Delta+\mu-4\gamma)U/(3\Psi_2)$ before the
    outer derivatives act [...] This defines an exact scalar differential expression $L_g U=0$";
  "Normalize the wave expression by its time--time principal coefficient";
  "L=L_2^{ab}\partial_a\partial_b+L_1^a\partial_a+L_0,\qquad \varphi=\dot U,\qquad
    L\varphi=\src=-(\dot L_2^{ab}\partial_a\partial_b U+\dot L_1^a\partial_a U+\dot L_0 U)";
  "Vary $a$ at fixed marked $x,t$"; the marked event (t, x) = (1, 0); the operator of U_- is the one of U_+ with
    the dyad legs exchanged (l <-> n, m <-> mbar), "by exchanging the dyad legs".
The remainder is src(1,0) - N^(2-m). The jets of P and B at the event are exact: f is expanded from its ODE and
B from its quadrature (Taylor polynomials of degree 6, more than the four derivatives used). Exact arithmetic.
Option --mutate: a must-fail control that lets the outer derivatives act only on the numerators (1/(3 Psi_2) held
constant), the reading the paper excludes.
"""
import json
import os
import sys

import sympy
from sympy import (Derivative, Function, I, Integer, Matrix, Poly, Rational, Symbol, diag, diff, exp, expand,
                   factorial, integrate, simplify, solve, sqrt, symbols)

MUTATE = '--mutate' in sys.argv[1:]
t, x, y, z = symbols('t x y z', positive=True)
a, N, ep, m_ = symbols('a N varepsilon m', positive=True)   # ep stands for N^(-m-2)
X = [t, x, y, z]
Pf = Function('P', real=True)(t, x)
Bf = Function('B', real=True)(t, x)
# paper (-+++): ds^2 = e^{2B}(-dt^2 + a^2 dx^2) + t(e^P dy^2 + e^{-P} dz^2)
g_mp = diag(-exp(2 * Bf), a**2 * exp(2 * Bf), t * exp(Pf), t * exp(-Pf))
g = -g_mp                                                      # signature (+---) for the NP quantities
gi = diag(exp(-2 * Bf), -exp(-2 * Bf) / a**2, -exp(-Pf) / t, -exp(Pf) / t)
assert simplify(g * gi - sympy.eye(4)) == sympy.zeros(4, 4)
n = 4
Gam = [[[simplify(sum(gi[A, d] * (diff(g[d, b], X[c]) + diff(g[d, c], X[b]) - diff(g[b, c], X[d]))
                      for d in range(n)) / 2) for c in range(n)] for b in range(n)] for A in range(n)]
Rup = {}
for A in range(n):
    for b in range(n):
        for c in range(n):
            for d in range(n):
                Rup[(A, b, c, d)] = (diff(Gam[A][d][b], X[c]) - diff(Gam[A][c][b], X[d])
                                     + sum(Gam[A][c][k] * Gam[k][d][b] - Gam[A][d][k] * Gam[k][c][b] for k in range(n)))
Ric = Matrix(n, n, lambda b, d: sum(Rup[(A, b, A, d)] for A in range(n)))


def contr(gm, A_, B_, C_, D_):
    """C(A,B,C,D) = g_{ae} R^e_{bcd} A^a B^b C^c D^d (Weyl = Riemann on the vacuum jets; checked below)."""
    tot = 0
    for p in range(4):
        for q in range(4):
            for r_ in range(4):
                for s in range(4):
                    if A_[p] != 0 and B_[q] != 0 and C_[r_] != 0 and D_[s] != 0:
                        tot += sum(gm[p, e] * Rup[(e, q, r_, s)] for e in range(4)) * A_[p] * B_[q] * C_[r_] * D_[s]
    return simplify(tot)


l = [exp(-Bf) / sqrt(2), exp(-Bf) / (a * sqrt(2)), 0, 0]      # paper: e^{-B}(d_t +- a^{-1} d_x)/sqrt 2
nv = [exp(-Bf) / sqrt(2), -exp(-Bf) / (a * sqrt(2)), 0, 0]
m = [0, 0, exp(-Pf / 2) / sqrt(2 * t), I * exp(Pf / 2) / sqrt(2 * t)]
mb = [0, 0, exp(-Pf / 2) / sqrt(2 * t), -I * exp(Pf / 2) / sqrt(2 * t)]
Uplus = contr(g_mp, l, m, l, m)          # paper: U_+ = C(l,m,l,m), positive raw contraction, signature -+++
Uminus = contr(g_mp, nv, mb, nv, mb)     # paper: U_- = C(n,mbar,n,mbar)
Psi2 = -contr(g, l, m, mb, nv)           # middle component; the same sign map as Psi_0 = U_+ (signature reversal)
checks = {'Psi0_equals_U_plus': simplify(-contr(g, l, m, l, m) - Uplus) == 0,
          'Psi1_Psi3_zero': contr(g, l, nv, l, m) == 0 and contr(g, l, nv, mb, nv) == 0}


def Dpm(F, s):
    return diff(F, t) + s * diff(F, x) / a


# paper: "-4e^{2B}U_\pm=D_\pm^2P+(t^{-1}-2D_\pm B)D_\pm P"
for s, U_ in ((1, Uplus), (-1, Uminus)):
    checks['displayed_U_formula_%s' % ('plus' if s > 0 else 'minus')] = simplify(
        -4 * exp(2 * Bf) * U_ - (Dpm(Dpm(Pf, s), s) + (1 / t - 2 * Dpm(Bf, s)) * Dpm(Pf, s))) == 0


def nab(V):
    Vl = [sum(g[A, b] * V[b] for b in range(4)) for A in range(4)]
    return [[diff(Vl[A], X[b]) - sum(Gam[c][A][b] * Vl[c] for c in range(4)) for b in range(4)] for A in range(4)]


def bil(Nn, A_, B_):
    return sum(Nn[p][q] * A_[p] * B_[q] for p in range(4) for q in range(4))


def spin(l_, n_, m_l, mb_l):
    Nl, Nn, Nm = nab(l_), nab(n_), nab(m_l)
    sc = {'kap': bil(Nl, m_l, l_), 'sig': bil(Nl, m_l, m_l), 'rho': bil(Nl, m_l, mb_l), 'tau': bil(Nl, m_l, n_),
          'nu': -bil(Nn, mb_l, n_), 'lam': -bil(Nn, mb_l, mb_l), 'mu': -bil(Nn, mb_l, m_l), 'pi': -bil(Nn, mb_l, l_),
          'eps': (bil(Nl, n_, l_) - bil(Nm, mb_l, l_)) / 2, 'gam': (bil(Nl, n_, n_) - bil(Nm, mb_l, n_)) / 2,
          'bet': (bil(Nl, n_, m_l) - bil(Nm, mb_l, m_l)) / 2, 'alp': (bil(Nl, n_, mb_l) - bil(Nm, mb_l, mb_l)) / 2}
    return {k: simplify(v) for k, v in sc.items()}


def dd(V, F):
    return sum(V[i] * diff(F, X[i]) for i in range(4))


Uf = Function('U')(t, x)
DERS = {'tt': Derivative(Uf, (t, 2)), 'tx': Derivative(Uf, t, x), 'xx': Derivative(Uf, (x, 2)),
        't': Derivative(Uf, t), 'x': Derivative(Uf, x)}


def operator(l_, n_, m_l, mb_l):
    """Normalized coefficients of L for the pole l_ of the dyad (l_, n_, m_l, mb_l)."""
    sc = spin(l_, n_, m_l, mb_l)
    cj = {k: sympy.conjugate(v) for k, v in sc.items()}
    Q = Symbol('Q')
    den = Q if MUTATE else Psi2          # plant: 1/(3 Psi_2) not differentiated by the outer derivatives
    sig_e = (dd(n_, Uf) + (sc['mu'] - 4 * sc['gam']) * Uf) / (3 * den)
    kap_e = (dd(mb_l, Uf) + (sc['pi'] - 4 * sc['alp']) * Uf) / (3 * den)
    Lg = (dd(l_, sig_e) + (-sc['rho'] - cj['rho'] - 3 * sc['eps'] + cj['eps']) * sig_e
          - (dd(m_l, kap_e) + (-sc['tau'] + cj['pi'] - cj['alp'] - 3 * sc['bet']) * kap_e) - Uf)
    Lg = expand(Lg.subs(Q, Psi2))
    sy = {k: Symbol('U_' + k) for k in DERS}
    U0 = Symbol('U_0')
    Ls = Lg.subs({DERS['tt']: sy['tt'], DERS['tx']: sy['tx'], DERS['xx']: sy['xx']})
    Ls = Ls.subs({DERS['t']: sy['t'], DERS['x']: sy['x']}).subs(Uf, U0)
    coef = {k: Ls.coeff(sy[k]) for k in DERS}
    coef['0'] = Ls.coeff(U0)
    assert simplify(Ls - sum(coef[k] * sy[k] for k in DERS) - coef['0'] * U0) == 0      # linear in U
    ctt = simplify(coef['tt'])
    return {k: simplify(v / ctt) for k, v in coef.items()}


# ------------------------------------------------------------------ exact jets of P and B at the marked event
K = 6
Tt = symbols('T')                        # T = t - 1
cs = [Symbol('c%d' % j) for j in range(K + 3)]
fs = sum(cs[j] * Tt**j for j in range(K + 3))
ode = expand((1 + Tt) * diff(fs, Tt, 2) + diff(fs, Tt) + (N / a)**2 * (1 + Tt) * fs)   # t f'' + f' + (N/a)^2 t f
sol = {cs[0]: Integer(1), cs[1]: Integer(0)}                                         # f(1) = 1, f'(1) = 0
for j in range(K + 1):
    sol[cs[j + 2]] = solve(ode.coeff(Tt, j).subs(sol), cs[j + 2])[0]
fpoly = sum(sol[cs[j]] * Tt**j for j in range(K + 1))
cospoly = sum((-1)**(k // 2) * (N * x)**k / factorial(k) for k in range(0, K + 1, 2))


def trunc(ex, deg):
    p = Poly(expand(ex), Tt, x)
    return sum(cf * Tt**i * x**j for (i, j), cf in p.terms() if i + j <= deg)


Ppoly = trunc(ep * fpoly * cospoly, K)
Bt = trunc(-Rational(1, 4) * sum((-Tt)**k for k in range(K + 1))
           + (1 + Tt) * (diff(Ppoly, Tt)**2 + diff(Ppoly, x)**2 / a**2) / 4, K - 1)
Bpoly = trunc(integrate(Bt, (Tt, 0, Tt)), K)                 # B(1, x) = 0
checks['B_x_constraint_through_order_4'] = trunc(diff(Bpoly, x) - (1 + Tt) * diff(Ppoly, Tt) * diff(Ppoly, x) / 2,
                                                 K - 2) == 0


def jets(poly):
    return {(j, k): diff(poly, Tt, j, x, k).subs({Tt: 0, x: 0}) for j in range(K + 1) for k in range(K + 1 - j)}


JP, JB = jets(Ppoly), jets(Bpoly)


def at_event(ex):
    reps = []
    for (j, k) in sorted(JP, key=lambda q: -(q[0] + q[1])):
        if j + k == 0 or j + k > K - 1:
            continue
        var = ([(t, j)] if j else []) + ([(x, k)] if k else [])
        reps.append((Derivative(Pf, *var), JP[(j, k)]))
        reps.append((Derivative(Bf, *var), JB[(j, k)]))
    ex = ex.subs(reps).subs({Pf: JP[(0, 0)], Bf: JB[(0, 0)]})
    return simplify(ex.subs({t: 1, x: 0}))


checks['vacuum_jet_at_event_through_order_2'] = all(
    at_event(F) == 0 for i in range(4) for j in range(i, 4)
    for F in (Ric[i, j], diff(Ric[i, j], t), diff(Ric[i, j], x), diff(Ric[i, j], t, 2), diff(Ric[i, j], t, x),
              diff(Ric[i, j], x, 2)))
# paper: "U_\pm(1,0)=\frac{N^{-m}}{2a^2},\qquad \partial_x^2 U_\pm(1,0)=-\frac{N^{2-m}}{2a^2}" (ep = N^{-m-2})
for nm, U_ in (('plus', Uplus), ('minus', Uminus)):
    checks['launch_value_U_%s' % nm] = simplify(at_event(U_) - N**2 * ep / (2 * a**2)) == 0
    checks['launch_dxx_U_%s' % nm] = simplify(at_event(diff(U_, x, 2)) + N**4 * ep / (2 * a**2)) == 0

results = {}
for nm, U_, dy in (('plus', Uplus, (l, nv, m, mb)), ('minus', Uminus, (nv, l, mb, m))):
    cn = operator(*dy)
    ce = {k: at_event(v) for k, v in cn.items()}
    # paper: "the clock-normalized principal part is $\partial_t^2-a^{-2}\partial_x^2$. Its $a$ derivative at $a=1$
    # is $2\partial_x^2$."
    checks['principal_part_%s' % nm] = (ce['tt'] == 1 and ce['tx'] == 0 and simplify(ce['xx'] + 1 / a**2) == 0)
    dot = {k: simplify(diff(v, a).subs(a, 1)) for k, v in ce.items()}
    Ujet = {'tt': diff(U_, t, 2), 'tx': diff(U_, t, x), 'xx': diff(U_, x, 2), 't': diff(U_, t), 'x': diff(U_, x),
            '0': U_}
    Uv = {k: simplify(at_event(v).subs(a, 1)) for k, v in Ujet.items()}
    src = expand(-sum(dot[k] * Uv[k] for k in Uv))
    srcN = expand(src.subs(ep, N**(-m_ - 2)))
    rem = expand(srcN - N**(2 - m_))
    results[nm] = {'normalized_coefficients_at_event': {k: str(v) for k, v in ce.items()},
                   'a_derivative_at_a1': {k: str(v) for k, v in dot.items()},
                   'U_jet_at_event_a1': {k: str(v) for k, v in Uv.items()},
                   'src_at_event': str(srcN), 'remainder_general_m': str(rem),
                   'remainder_m2': str(rem.subs(m_, 2)), 'remainder_m3': str(rem.subs(m_, 3))}
    results[nm]['_rem'] = rem

printed = {2: Rational(-9, 8) * N**-2, 3: Rational(-9, 8) * N**-3}     # paper: "exactly $-\tfrac98N^{-m}$ for $m=2,3$"
agree = all(simplify(results[nm]['_rem'].subs(m_, mv) - printed[mv]) == 0 for nm in results for mv in (2, 3))
ok = agree and all(checks.values())
verdict = 'AGREES' if ok else 'DIFFERS'
for nm in results:
    results[nm].pop('_rem')
computed = {'rays': results, 'checks': {k: bool(v) for k, v in checks.items()}}
paper = {'remainder_m2': str(printed[2]), 'remainder_m3': str(printed[3]), 'principal': 'N^(2-m)'}
inputs = {'metric': 'e^{2B}(-dt^2 + a^2 dx^2) + t(e^P dy^2 + e^{-P} dz^2)',
          'P': 'N^(-m-2) f(t;a) cos(N x), f(1) = 1, f\'(1) = 0', 'event': '(t, x) = (1, 0)', 'variation': 'd/da at a = 1',
          'taylor_degree': K, 'mutate': MUTATE}
print('inputs:', json.dumps(inputs, sort_keys=True))
print('computed value:', json.dumps(computed, sort_keys=True))
print('manuscript value:', json.dumps(paper, sort_keys=True))
print(verdict)
print('python', sys.version)
print('sympy', sympy.__version__)
here = os.path.dirname(os.path.abspath(__file__))
name = 'gowdy_source_remainder_mutated.json' if MUTATE else 'gowdy_source_remainder.json'
with open(os.path.join(here, name), 'w', encoding='utf-8') as fh:
    json.dump({'inputs': inputs, 'computed': computed, 'manuscript': paper, 'verdict': verdict,
               'python': sys.version, 'sympy': sympy.__version__}, fh, indent=1, sort_keys=True)
    fh.write('\n')
sys.exit(0 if verdict == 'AGREES' else 1)
