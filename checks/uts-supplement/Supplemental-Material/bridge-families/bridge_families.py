"""The two analytic vacuum families with the same Weyl tensor at a marked event (the "visibility" proposition of
the transition): event data, the table of differential data, and the leading bending and shear of the four
principal rays, from the printed initial data alone.

Paper, proposition "Transition . visibility":
    "Take the time-symmetric vacuum initial data \\(h=u^4\\delta\\), \\(K_{ij}=0\\) with
     u=1+1/r+\\epsilon(x^2-y^2)(1+r^{-5})+d(x^2-y^2)(z-1),\\qquad d\\in\\{\\epsilon,\\epsilon^2\\},
     at the marked point \\(p=(0,0,1)\\), and their local analytic vacuum developments."
and the paragraph "Event data of the pair" with its table (lambda, dzeta(l), X(l), largest bending, shear
modulus) and the sentence on the frame l', m' = m + z n.

Route (no time evolution is needed). On a time-symmetric vacuum slice the Weyl tensor is purely electric, with
C(U,e_i,U,e_j) = -Ric(h)_ij and C(e_i,e_j,e_k,e_l) = -Riem(h)_ijkl (Gauss equation with K = 0; signature +---),
and both hold on the whole slice, so their spatial derivatives at p follow from the 3-metric. The magnetic part
vanishes on the slice; its time derivative is minus the curl of the electric part, which the script shows to be
zero at p. Hence the whole first covariant derivative of the Weyl tensor along U vanishes at p, and so do the
U-derivatives of every field built algebraically from the Weyl tensor (the canonical observer U, the symmetric
transverse frame, the principal directions). Together with K = 0 this gives nabla U = 0 at p, and every
first-order optical quantity at p is a spatial derivative computed from h.
Exact arithmetic throughout (SymPy, rational functions of epsilon, d and tau).

Run: python3 bridge_families.py              (writes bridge_families.json beside itself)
     python3 bridge_families.py --mutate unit_energy_off
         (control: the gate's ray normalization L = U + u-hat is replaced by the frame ray l' itself, i.e. the
          boost factor f is set to 1; must report DIFFERS and exit 1; its JSON goes to the current directory)
"""
import itertools
import json
import os
import sys
import time

import sympy as sp
from sympy import I, Rational, S, sqrt

T0 = time.time()
MUTATE = None
if len(sys.argv) > 1:
    if len(sys.argv) == 3 and sys.argv[1] == '--mutate' and sys.argv[2] in ('unit_energy_off',):
        MUTATE = sys.argv[2]
    else:
        raise SystemExit('usage: bridge_families.py [--mutate unit_energy_off]')

XSYM = sp.Symbol('xx')


def exact_equal(a, b):
    dd = sp.simplify(sp.factor(sp.sympify(a) - sp.sympify(b)))
    if dd == 0:
        return True
    if not dd.free_symbols:
        try:
            return sp.minimal_polynomial(dd, XSYM) == XSYM
        except Exception:
            return False
    return False


x, y, z = sp.symbols('x y z', real=True)
eps, d, tau = sp.symbols('epsilon d tau', positive=True)
XS = [x, y, z]
rr = sp.sqrt(x**2 + y**2 + z**2)
# paper: "u=1+1/r+\epsilon(x^2-y^2)(1+r^{-5})+d(x^2-y^2)(z-1)"
u_exact = 1 + 1 / rr + eps * (x**2 - y**2) * (1 + rr**-5) + d * (x**2 - y**2) * (z - 1)
P0 = {x: 0, y: 0, z: 1}           # paper: "at the marked point \(p=(0,0,1)\)"

# ------------------------------------------------------------------ the data
harmonic = sp.simplify(sum(sp.diff(u_exact, v, 2) for v in XS)) == 0   # Hamiltonian constraint R(h) = 0 with K = 0
# exact Taylor polynomial of order 3 at p (all derivatives up to order 3 at p are those of u)
u = 0
for a1, a2, a3 in itertools.product(range(4), repeat=3):
    if a1 + a2 + a3 <= 3:
        c = sp.diff(u_exact, x, a1, y, a2, z, a3).subs(P0) if (a1 + a2 + a3) else u_exact.subs(P0)
        u += sp.simplify(c) * x**a1 * y**a2 * (z - 1)**a3 / (sp.factorial(a1) * sp.factorial(a2) * sp.factorial(a3))
u = sp.expand(u)
om = 2 * sp.log(u)                 # h = u^4 delta = e^{2 om} delta
dom = [sp.diff(om, v) for v in XS]
Gam = [[[(1 if k == i else 0) * dom[j] + (1 if k == j else 0) * dom[i] - (1 if i == j else 0) * dom[k]
         for j in range(3)] for i in range(3)] for k in range(3)]          # Gam[k][i][j] = Gamma^k_ij


def at(e):
    return sp.simplify(sp.sympify(e).subs(P0))


# Ricci of h: R_ij = d_k G^k_ij - d_j G^k_ik + G^k_kl G^l_ij - G^k_jl G^l_ik
Ric = [[sum(sp.diff(Gam[k][i][j], XS[k]) for k in range(3))
        - sum(sp.diff(Gam[k][i][k], XS[j]) for k in range(3))
        + sum(Gam[k][k][l] * Gam[l][i][j] - Gam[k][j][l] * Gam[l][i][k] for k in range(3) for l in range(3))
        for j in range(3)] for i in range(3)]
u0 = at(u)
Ricp = sp.Matrix(3, 3, lambda i, j: at(Ric[i][j]))
scal_p = at(sum(Ric[i][i] for i in range(3)) / u**4)
# frame e_i = u^-2 d_i (orthonormal for h); E-hat_ij := Ric(h)(e_i, e_j); its covariant derivative D_k
Eh = (Ricp / u0**4).applyfunc(sp.simplify)
DE = [[[sp.simplify(at(sp.diff(Ric[i][j], XS[k]) - sum(Gam[l][k][i] * Ric[l][j] + Gam[l][k][j] * Ric[i][l]
                                                     for l in range(3))) / u0**6)
        for j in range(3)] for i in range(3)] for k in range(3)]            # DE[k][i][j] = (D_{e_k} Ric)(e_i, e_j)
# the d-term does not reach the Weyl tensor at p: u, du, ddu at p are independent of d
same_weyl = all(sp.diff(Eh[i, j], d) == 0 for i in range(3) for j in range(3))

# ------------------------------------------------------------------ Weyl tensor at p and the NP scalars
# Spacetime frame (U, e_1, e_2, e_3), g = diag(1, -1, -1, -1). Vacuum + Gauss with K = 0:
#   C(U,e_i,U,e_j) = -Ric(h)_ij,  C(e_i,e_j,e_k,e_l) = -Riem(h)_ijkl,  C(U,e_i,e_j,e_k) = 0,
# with Riem(h)_ijkl = d_ik Ric_jl - d_il Ric_jk - d_jk Ric_il + d_jl Ric_ik in three dimensions (R(h) = 0).
eta = sp.diag(1, -1, -1, -1)


def weyl_from(Em):
    C = {}
    for a, b, c, e in itertools.product(range(4), repeat=4):
        C[(a, b, c, e)] = S.Zero
    for i, j in itertools.product(range(3), repeat=2):
        for (a, b, c, e, sgn) in ((0, i + 1, 0, j + 1, 1), (i + 1, 0, j + 1, 0, 1), (0, i + 1, j + 1, 0, -1),
                                  (i + 1, 0, 0, j + 1, -1)):
            C[(a, b, c, e)] = -sgn * Em[i, j]
    dl = lambda i, j: 1 if i == j else 0
    for i, j, k, l in itertools.product(range(3), repeat=4):
        C[(i + 1, j + 1, k + 1, l + 1)] = -(dl(i, k) * Em[j, l] - dl(i, l) * Em[j, k] - dl(j, k) * Em[i, l] +
                                            dl(j, l) * Em[i, k])
    return C


def contract(C, A, B, Cv, D):
    return sp.simplify(sum(C[(a, b, c, e)] * A[a] * B[b] * Cv[c] * D[e]
                           for a, b, c, e in itertools.product(range(4), repeat=4) if C[(a, b, c, e)] != 0))


Cw = weyl_from(Eh)
traceless = all(sp.simplify(sum(eta[a, a] * Cw[(a, b, a, e)] for a in range(4))) == 0
                for b in range(4) for e in range(4))
# NP sign: Psi_2 = s C(l,m,mbar,n) with s = -1 for the Riemann convention R^a_bcd = d_c G^a_db - ...
# (the paper: "the Weyl sign by $\Psi_2=-M/r^3$ in Schwarzschild"); checked below on the epsilon = 0 member,
# which is Schwarzschild with M = 2 (u = 1 + M/(2r)) at areal radius r u^2 = 4: Psi_2 = -2/64 = -1/32.
s_np = -1
U4 = sp.Matrix([1, 0, 0, 0])
ex, ey, ez = sp.Matrix([0, 1, 0, 0]), sp.Matrix([0, 0, 1, 0]), sp.Matrix([0, 0, 0, 1])
# choice (symmetric transverse frame): l = (U + Z)/sqrt2, n = (U - Z)/sqrt2 with Z = e_3 the eigenvector of the
# isolated eigenvalue, pointing outward (+z) at p, and m = (e_1 + i e_2)/sqrt2. The paper prints l's side (e_z points outward;
# section "A differential atlas of vacuum speciality"); the side fixes the common sign of lambda, dzeta(l) and X(l) (all three flip with Z -> -Z).
l4 = (U4 + ez) / sqrt(2)
n4 = (U4 - ez) / sqrt(2)
m4 = (ex + I * ey) / sqrt(2)
mb4 = (ex - I * ey) / sqrt(2)
Psi = [s_np * contract(Cw, l4, m4, l4, m4), s_np * contract(Cw, l4, n4, l4, m4), s_np * contract(Cw, l4, m4, mb4, n4),
       s_np * contract(Cw, l4, n4, mb4, n4), s_np * contract(Cw, n4, mb4, n4, mb4)]
Psi = [sp.simplify(v) for v in Psi]
zeta = sp.simplify(Psi[0] / Psi[2])

# ------------------------------------------------------------------ first derivatives on the slice
lam_e = [Eh[0, 0], Eh[1, 1], Eh[2, 2]]


def De_frame(k, i):
    """(D_{e_k} e_i) for the eigenframe field of Ric(h), as a 3-vector of frame components."""
    return [S.Zero if j == i else sp.simplify(DE[k][j][i] / (lam_e[i] - lam_e[j])) for j in range(3)]


Dframe = [[De_frame(k, i) for i in range(3)] for k in range(3)]       # Dframe[k][i] = D_{e_k} e_i
Dlam = [[DE[k][i][i] for i in range(3)] for k in range(3)]             # e_k(lambda_i)
grad_zeta = [sp.simplify(((Dlam[k][0] - Dlam[k][1]) * lam_e[2] - (lam_e[0] - lam_e[1]) * Dlam[k][2]) / lam_e[2]**2)
             for k in range(3)]                                         # zeta = (lambda_1 - lambda_2)/lambda_3
zeta_ratio_ok = sp.simplify(zeta - (lam_e[0] - lam_e[1]) / lam_e[2]) == 0
# curl of the electric part at p (its symmetric part is minus the time derivative of the magnetic part)
LC = sp.LeviCivita
curl = sp.Matrix(3, 3, lambda i, j: sp.simplify(sum(LC(i, k, l) * DE[k][l][j] for k in range(3) for l in range(3))))
curl_zero = curl == sp.zeros(3, 3)
divE_zero = all(sp.simplify(sum(DE[k][k][j] for k in range(3))) == 0 for j in range(3))

h3 = lambda A, B: sp.expand(sum(A[i] * B[i] for i in range(3)))          # h in the orthonormal frame
mv = [1 / sqrt(2), I / sqrt(2), 0]
mbv = [1 / sqrt(2), -I / sqrt(2), 0]


def Dvec(V, Wcomp):
    """D_V of the field W = sum_i W^i e_i at p, with W^i constants at p plus their derivatives given in Wcomp:
    Wcomp = (values W^i, derivative function k -> [e_k(W^i)])."""
    vals, dvals = Wcomp
    out = [S.Zero] * 3
    for k in range(3):
        if V[k] == 0:
            continue
        dk = dvals(k)
        for i in range(3):
            out[i] += V[k] * dk[i]
            if vals[i] != 0:
                for j in range(3):
                    out[j] += V[k] * vals[i] * Dframe[k][i][j]
    return [sp.simplify(o) for o in out]


Zfield = ([S.Zero, S.Zero, S.One], lambda k: [S.Zero] * 3)
# NP coefficients of the symmetric transverse frame at p (nabla U = 0, U-derivatives of the frame zero):
# sigma = g(m, nabla_m l) = -(1/sqrt2) h(m, D_m Z), lambda = -g(mbar, nabla_mbar n) = -(1/sqrt2) h(mbar, D_mbar Z),
# kappa = g(m, nabla_l l) = -(1/2) h(m, D_Z Z), nu = -g(mbar, nabla_n n) = (1/2) h(mbar, D_Z Z)
DZ_m = Dvec(mv, Zfield)
DZ_mb = Dvec(mbv, Zfield)
DZ_Z = Dvec([0, 0, 1], Zfield)
sigma_np = sp.simplify(-h3(mv, DZ_m) / sqrt(2))
lam_np = sp.simplify(-h3(mbv, DZ_mb) / sqrt(2))
kappa_np = sp.simplify(-h3(mv, DZ_Z) / 2)
nu_np = sp.simplify(h3(mbv, DZ_Z) / 2)
# paper: "b=(\lambda,-\sigma,\nu,-\kappa)" on (l, n, m, mbar)
b = [lam_np, -sigma_np, nu_np, -kappa_np]
# dzeta on (l, n, m, mbar): U(zeta) = 0 at p
dzeta = [grad_zeta[2] / sqrt(2), -grad_zeta[2] / sqrt(2), (grad_zeta[0] + I * grad_zeta[1]) / sqrt(2),
         (grad_zeta[0] - I * grad_zeta[1]) / sqrt(2)]
dzeta = [sp.simplify(v) for v in dzeta]
# paper Eq. (X): "X=-b-\tfrac23\dd\zeta+\tfrac23\zeta^2 b"
Xc = [sp.simplify(-b[i] - Rational(2, 3) * dzeta[i] + Rational(2, 3) * zeta**2 * b[i]) for i in range(4)]

# ------------------------------------------------------------------ the four principal rays
# Principal null directions of a purely electric Weyl tensor: L = U + u-hat with u-hat normal to a circular
# section of Ric(h): u-hat = (0, +-sin th, +-cos th) in the eigenframe, cos^2 th = (l_1 - l_3)/(l_2 - l_3)
# (l_2 the largest, l_3 the smallest eigenvalue at p for small epsilon > 0). Checked: Psi_0 of each ray vanishes.
c2 = (lam_e[0] - lam_e[2]) / (lam_e[1] - lam_e[2])
# paper: "Write \epsilon=\frac{3\tau^2}{4(1+\tau^4)}." Then cos th = (1-tau^2)/(1+tau^2), sin th = 2tau/(1+tau^2)
# for 0 < tau < 1 (checked against cos^2 th below).
EPS_TAU = 3 * tau**2 / (4 * (1 + tau**4))
cth = (1 - tau**2) / (1 + tau**2)
sth = 2 * tau / (1 + tau**2)
angle_ok = sp.simplify(c2.subs(eps, EPS_TAU) - cth**2) == 0
dc2 = [sp.simplify(((Dlam[k][0] - Dlam[k][2]) * (lam_e[1] - lam_e[2]) - (lam_e[0] - lam_e[2]) * (Dlam[k][1] - Dlam[k][2]))
                   / (lam_e[1] - lam_e[2])**2) for k in range(3)]
dcth = [dc2[k] / (2 * cth) for k in range(3)]
dsth = [-dc2[k] / (2 * sth) for k in range(3)]
def on_tau(e):
    return sp.simplify(sp.factor(sp.sympify(e).subs(eps, EPS_TAU)))


rays = {}
for s1, s2 in ((1, 1), (-1, 1), (1, -1), (-1, -1)):
    uh = [S.Zero, s1 * sth, s2 * cth]
    field = (uh, lambda k, s1=s1, s2=s2: [S.Zero, s1 * dsth[k], s2 * dcth[k]])
    a_ = [S.One, S.Zero, S.Zero]                           # e_1, orthogonal to u-hat
    b_ = [S.Zero, s2 * cth, -s1 * sth]                      # completes (a, b, u-hat) in the screen
    mL = [(a_[i] + I * b_[i]) / sqrt(2) for i in range(3)]
    acc = Dvec(uh, field)                                   # D_{u-hat} u-hat
    kap_L = -h3(mL, acc)                                    # g(m_L, nabla_L L), L = U + u-hat
    sig_L = -h3(mL, Dvec(mL, field))                        # g(m_L, nabla_{m_L} L)
    # the NP frame of the paper's rate appendix: l' = l + zbar m + z mbar + |z|^2 n, m' = m + z n, z = +-i tau
    # (near pair about l); for the far pair the same with (l, n, m, mbar) -> (n, l, mbar, m).
    zt = I * tau * s1 * s2                                  # root in the frame of its own axis
    near = (s2 == 1)
    Zs = 1 if near else -1                                  # spatial axis of the frame ray
    mF = mv if near else mbv
    mpr = [mF[i] + zt * (-Zs) * (1 if i == 2 else 0) / sqrt(2) for i in range(3)]   # spatial part of m + z n
    phi = (1 + tau**2) / sqrt(2)                            # l' = phi (U + u-hat)
    kap_p = -phi**2 * h3(mpr, acc)
    sig_p = -phi * h3(mpr, Dvec(mpr, field))
    # check that l'(z) is this ray: spatial part of l + zbar m + z mbar + |z|^2 n over its U-part
    lsp = [((zt.conjugate() * mF[i] + zt * (mF[i].conjugate() if i < 2 else 0)) +
            (Zs * (1 - tau**2) / sqrt(2) if i == 2 else 0)) for i in range(3)]
    lsp = [sp.simplify(v / phi) for v in lsp]
    ray_ok = all(exact_equal(on_tau(lsp[i]), on_tau(uh[i])) for i in range(3))
    # Psi_0 of the ray vanishes: Ric(h) restricted to the screen of u-hat is a multiple of the identity
    scr = sp.simplify(h3(mL, [sum(Eh[i, j] * mL[j] for j in range(3)) for i in range(3)]))
    rays[(s1, s2)] = dict(uhat=uh, kappa_L=kap_L, sigma_L=sig_L, kappa_frame=kap_p, sigma_frame=sig_p,
                          ray_is_frame_ray=ray_ok, principal=on_tau(scr) == 0, z=zt, near=near)


def modulus_sq(e):
    e = on_tau(e)
    return sp.simplify(sp.factor(sp.expand(e * sp.conjugate(e))))


def leading(modsq):
    """leading term c tau^k of sqrt(modsq) as tau -> 0, exact."""
    ser = sp.series(modsq, tau, 0, 14).removeO()
    if sp.expand(ser) == 0:
        return S.Zero
    lt = sp.Poly(sp.expand(ser), tau).terms()[-1]      # lowest power
    (k,), c = lt
    return sp.simplify(sp.sqrt(c) * tau**Rational(k, 2))


# ------------------------------------------------------------------ comparisons
lines = []
ok_all = True


def compare(label, computed, printed, line):
    global ok_all
    ag = exact_equal(computed, printed)
    ok_all = ok_all and ag
    v = 'AGREES' if ag else 'DIFFERS'
    lines.append('%-46s computed %-44s printed %-36s %s  (paper: %s)'
                 % (label, sp.sstr(sp.factor(computed)), sp.sstr(printed), v, line))
    return {'computed': sp.sstr(sp.factor(computed)), 'printed': sp.sstr(printed), 'verdict': v, 'paper_lines': line}


res = {'data': {}, 'families': {}}
R0 = res['data']
R0['u harmonic (Hamiltonian constraint with K = 0)'] = compare('u harmonic: Laplacian u', 0 if harmonic else 1, 0, 'Prop. 22 (Sec. 10)')
R0['R(h) at p'] = compare('scalar curvature of h at p', scal_p, 0, 'Prop. 22 (Sec. 10)')
R0['same Weyl tensor for both d'] = compare('Ric(h) at p independent of d', 0 if same_weyl else 1, 0, 'Prop. 22; Sec. 10, text after Prop. 22')
R0['Weyl traceless (sign check)'] = compare('Weyl tensor built from Ric(h) traceless', 0 if traceless else 1, 0,
                                           'route check')
for i, pv in enumerate([-eps / 4, 0, -Rational(1, 32), 0, -eps / 4]):
    R0['Psi_%d' % i] = compare('Psi_%d at p' % i, Psi[i], pv, 'Prop. 22, event data of the pair')
R0['zeta'] = compare('zeta = Psi_0/Psi_2', zeta, 8 * eps, 'Prop. 22, event data of the pair; Sec. 5.4, table')
R0['cos th in tau'] = compare('cos^2 th = (l1 - l3)/(l2 - l3) at epsilon(tau)', 0 if angle_ok else 1, 0,
                              'route check')
R0['zeta = (l1 - l2)/l3'] = compare('zeta = (lambda_1 - lambda_2)/lambda_3', 0 if zeta_ratio_ok else 1, 0,
                                    'route check')
R0['Schwarzschild at epsilon = 0'] = compare('Psi_2 at epsilon = 0 vs -M/R^3, M = 2, R = 4', Psi[2].subs(eps, 0),
                                             -Rational(2, 64), 'Prop. 22 (calibration)')
R0['curl E at p'] = compare('curl of the electric part at p (all 9)', sp.Matrix(curl).norm(), 0, 'route check')
R0['div E at p'] = compare('divergence of the electric part at p', 0 if divE_zero else 1, 0, 'route check')
R0['epsilon(tau)'] = compare('zeta(1+z^4)+6z^2 at epsilon(tau)', sp.factor(sp.expand(
    (8 * EPS_TAU * (1 + z**4) + 6 * z**2) * (1 + tau**4) / (6 * tau**2))),
    sp.expand((z**2 + tau**2) * (1 + tau**2 * z**2) / tau**2), 'Prop. 22, event data of the pair; App. A.3')
for root in (I * tau, -I * tau, I / tau, -I / tau):
    R0['root %s' % root] = compare('  quartic at z = %s' % root,
                                   sp.simplify((8 * EPS_TAU * (1 + root**4) + 6 * root**2)), 0, 'not printed (brief)')
R0['near root branch'] = compare('z^2 = -zeta/(3+sqrt(9-zeta^2)) at tau', sp.simplify(sp.factor(
    -8 * EPS_TAU / (3 + sp.sqrt(sp.factor(9 - 64 * EPS_TAU**2)))).subs(tau, Rational(1, 3))), -Rational(1, 9),
    'App. A.3 (at tau = 1/3)')

for dname, dval in (('d=epsilon', eps), ('d=epsilon^2', eps**2)):
    F = {}
    sub = {d: dval}
    bb = [sp.simplify(v.subs(sub)) for v in b]
    dz = [sp.simplify(v.subs(sub)) for v in dzeta]
    XX = [sp.simplify(v.subs(sub)) for v in Xc]
    lines.append('Family %s:' % dname)
    F['lambda'] = compare('  lambda in b = (lambda, -lambda, 0, 0)', bb[0], 3 * sqrt(2) * dval / (128 * eps**2 - 18),
                          'Prop. 22, event-data table')
    F['b = (lambda, -lambda, 0, 0)'] = compare('  b + (0, lambda, 0, 0) - (lambda, 0, 0, 0)',
                                               sp.Matrix([bb[0] - bb[0], bb[1] + bb[0], bb[2], bb[3]]).norm(), 0,
                                               'Prop. 22, event-data table and the text after it')
    F['dzeta(l)'] = compare('  dzeta(l)', dz[0], sqrt(2) * dval / 2, 'Prop. 22, event-data table')
    F['dzeta(n) = -dzeta(l)'] = compare('  dzeta(n) + dzeta(l)', dz[1] + dz[0], 0, 'Prop. 22, event-data table')
    F['dzeta(m), dzeta(mbar)'] = compare('  dzeta(m), dzeta(mbar)', sp.Matrix([dz[2], dz[3]]).norm(), 0, 'Prop. 22, text after the event-data table')
    F['X(l)'] = compare('  X(l)', XX[0], sqrt(2) * (256 * eps**2 + 9) * dval / (6 * (64 * eps**2 - 9)), 'Prop. 22, event-data table')
    F['X(n) = -X(l)'] = compare('  X(n) + X(l)', XX[1] + XX[0], 0, 'Prop. 22, event-data table')
    F['X(m), X(mbar)'] = compare('  X(m), X(mbar)', sp.Matrix([XX[2], XX[3]]).norm(), 0, 'Prop. 22, text after the event-data table')
    per_ray = {}
    lead = {'bend_L': [], 'shear_L': [], 'bend_F': [], 'shear_F': []}
    for key, rv in rays.items():
        kL = rv['kappa_L'].subs(sub)
        sL = rv['sigma_L'].subs(sub)
        kF = rv['kappa_frame'].subs(sub)
        sF = rv['sigma_frame'].subs(sub)
        if MUTATE == 'unit_energy_off':
            # plant: the gate's ray L = U + u-hat replaced by l' (boost factor f = sqrt2/(1+tau^2) set to 1)
            kL, sL = kF, sF
        mk = {nm: leading(modulus_sq(v)) for nm, v in (('bend_L', kL), ('shear_L', sL), ('bend_F', kF), ('shear_F', sF))}
        for nm in lead:
            lead[nm].append(mk[nm])
        # paper: "The bending ... equals $-X(l)/(4z)$ at leading order" (near pair; far pair X(n)/(4z))
        Xslot = XX[0] if rv['near'] else XX[1]
        sgn = -1 if rv['near'] else 1
        ratio = sp.limit(on_tau(kF / (sgn * Xslot / (4 * rv['z']))), tau, 0)
        per_ray['u-hat = (0, %s sin th, %s cos th)' % ('+' if key[0] > 0 else '-', '+' if key[1] > 0 else '-')] = {
            'principal': bool(rv['principal']), 'frame ray l\'(z) is this ray': bool(rv['ray_is_frame_ray']),
            'z': sp.sstr(rv['z']), 'leading |bending|, L = U + u-hat': sp.sstr(mk['bend_L']),
            'leading |shear|, L = U + u-hat, screen orthogonal to U': sp.sstr(mk['shear_L']),
            "leading |bending|, frame l'": sp.sstr(mk['bend_F']), "leading |shear|, frame l', m' = m + z n": sp.sstr(mk['shear_F']),
            "bending(l') / (-+X/(4z)) as tau -> 0": sp.sstr(ratio)}
        # near pair: the ratio is 1. Far pair: the paper's "X(n)/(4z)" holds when the far frame keeps the
        # chirality of m (m' = m + zbar l, conjugate bending); in the frame (n, l, mbar, m) used here the leading
        # term is -X(n)/(4z), i.e. the ratio is -1. Moduli do not depend on this choice.
        ok_all = ok_all and rv['principal'] and rv['ray_is_frame_ray'] and (ratio == 1 if rv['near'] else ratio == -1)
    F['per ray'] = per_ray

    def largest(vals):
        # leading terms c tau^k: the largest for small tau has the lowest k, then the largest c
        return max(vals, key=lambda v: (-v.as_coeff_exponent(tau)[1], float(v.as_coeff_exponent(tau)[0])))
    pb = (sqrt(2) / 16 * tau, Rational(3, 1) * sqrt(2) / 64 * tau**3)[dname == 'd=epsilon^2']
    ps = (Rational(3, 8) * tau**2, Rational(9, 32) * tau**4)[dname == 'd=epsilon^2']
    pbF = (sqrt(2) / 32 * tau, 3 * sqrt(2) / 128 * tau**3)[dname == 'd=epsilon^2']
    psF = (5 * sqrt(2) / 32 * tau**2, 15 * sqrt(2) / 128 * tau**4)[dname == 'd=epsilon^2']
    F['largest bending'] = compare('  largest bending (leading, L = U + u-hat)', largest(lead['bend_L']), pb, 'Prop. 22, event-data table')
    F['shear modulus'] = compare('  shear modulus (leading, largest of four)', largest(lead['shear_L']), ps, 'Prop. 22, event-data table')
    F["l' frame bending"] = compare("  frame l': leading bending modulus", largest(lead['bend_F']), pbF, 'Prop. 22, text after the event-data table')
    F["l' frame shear"] = compare("  frame l', m' = m + z n: leading shear modulus", largest(lead['shear_F']), psF, 'Prop. 22, text after the event-data table')
    F['all four shear moduli equal'] = all(exact_equal(v, lead['shear_L'][0]) for v in lead['shear_L'])
    F['all four bending moduli equal'] = all(exact_equal(v, lead['bend_L'][0]) for v in lead['bend_L'])
    # boost check: L = f l' with f = sqrt2/(1+tau^2) -> sqrt2, so the bending is multiplied by f^2 -> 2
    F["bending(L)/bending(l') -> 2"] = compare("  bending(L)/bending(l') at leading order",
                                               largest(lead['bend_L']) / largest(lead['bend_F']), 2, 'Prop. 22, text after the event-data table')
    # Section table (paper: Sec. 5.4): exponents of zeta, with zeta = 6 tau^2/(1 + tau^4) ~ 6 tau^2
    ex_b = largest(lead['bend_L']).as_coeff_exponent(tau)[1] / 2
    ex_s = largest(lead['shear_L']).as_coeff_exponent(tau)[1] / 2
    ex_X = sp.limit(sp.log(sp.Abs(on_tau(XX[0]))) / sp.log(tau), tau, 0) / 2
    pe = (Rational(1, 2), Rational(3, 2))[dname == 'd=epsilon^2']
    F['order of largest bending in |zeta|'] = compare('  bending ~ |zeta|^k, k', ex_b, pe, 'Sec. 5.4, table; Prop. 22; App. J.3, Table 12')
    F['order of shear in |zeta|'] = compare('  shear ~ |zeta|^k, k', ex_s, (1, 2)[dname == 'd=epsilon^2'], 'Sec. 5.4, table; Prop. 22')
    F['order of |X| in |zeta|'] = compare('  |X| ~ |zeta|^k, k', ex_X, (1, 2)[dname == 'd=epsilon^2'], 'Sec. 5.4, table; Prop. 22')
    res['families'][dname] = F

# ------------------------------------------------------------------ frame variants (informative, not gated)
# The paper prints which eigenvector is Re m and on which side of p the leg l points (section "A differential atlas of vacuum speciality"). Recompute the signed
# entries for m = (e_1 + i e_2)/sqrt2 or (e_2 + i e_1)/sqrt2 and Z = +e_3 or -e_3 (outward or inward at p).


def frame_variant(swap_xy, zsign, dval):
    m3 = [I / sqrt(2), 1 / sqrt(2), S.Zero] if swap_xy else [1 / sqrt(2), I / sqrt(2), S.Zero]
    mb3 = [sp.conjugate(c) for c in m3]
    l_ = (U4 + zsign * ez) / sqrt(2)
    n_ = (U4 - zsign * ez) / sqrt(2)
    m_ = sp.Matrix([0] + m3)
    mb_ = sp.Matrix([0] + mb3)
    P0v = s_np * contract(Cw, l_, m_, l_, m_)
    P2v = s_np * contract(Cw, l_, m_, mb_, n_)
    zv = sp.simplify(P0v / P2v)
    sgn_z = sp.simplify(zv / zeta)                        # +-1
    Zf = ([S.Zero, S.Zero, S.One * zsign], lambda k: [S.Zero] * 3)
    lam_v = sp.simplify(-h3(mb3, Dvec(mb3, Zf)) / sqrt(2)).subs(d, dval)
    sig_v = sp.simplify(-h3(m3, Dvec(m3, Zf)) / sqrt(2)).subs(d, dval)
    dzl = sp.simplify(sgn_z * zsign * grad_zeta[2] / sqrt(2)).subs(d, dval)
    Xl = sp.simplify(-lam_v - Rational(2, 3) * dzl + Rational(2, 3) * zv**2 * lam_v)
    orient = sp.simplify(sp.Matrix.hstack(l_, n_, m_, mb_).det())   # eps(l,n,m,mbar) for eps(U,e1,e2,e3) = 1
    return {'Psi_0': sp.sstr(sp.simplify(P0v)), 'zeta': sp.sstr(zv), 'lambda': sp.sstr(sp.factor(lam_v)),
            'sigma': sp.sstr(sp.factor(sig_v)), 'dzeta(l)': sp.sstr(dzl), 'X(l)': sp.sstr(sp.factor(Xl)),
            'eps(l,n,m,mbar) = %s eps(U,e1,e2,e3)' % sp.sstr(orient): True}


variants = {}
for swap_xy, zsign in itertools.product((False, True), (1, -1)):
    key = 'm = (%s)/sqrt2, Z = %s' % ('e_2 + i e_1' if swap_xy else 'e_1 + i e_2', '+e_3 (outward)' if zsign == 1
                                      else '-e_3 (inward)')
    variants[key] = frame_variant(swap_xy, zsign, eps)
    lines.append('variant %-45s %s' % (key, variants[key]))
res['frame variants, d = epsilon (not gated)'] = variants

# the Section table (orders in zeta): from the leading terms, with zeta = 6 tau^2/(1 + tau^4)
verdict = 'AGREES' if ok_all else 'DIFFERS'
for ln in lines:
    print(ln)
conv = {
    'signature': '(+---), l.n = 1, m.mbar = -1; NP kappa = g(m, nabla_l l), sigma = g(m, nabla_m l), '
                 'lambda = -g(mbar, nabla_mbar n), nu = -g(mbar, nabla_n n); b = (lambda, -sigma, nu, -kappa) on (l, n, m, mbar)',
    'weyl_sign': 'Psi_2 = -C(l,m,mbar,n) (Riemann R^a_bcd = d_c G^a_db - ...), i.e. Psi_2 = -M/r^3 on Schwarzschild',
    'slice': 'C(U,e_i,U,e_j) = -Ric(h)_ij, C(e_i,e_j,e_k,e_l) = -Riem(h)_ijkl, magnetic part zero; nabla_U C = 0 at p '
             'because curl E = 0 at p',
    'frame': 'U = unit normal of the slice (the canonical observer), Z = e_3 = +z eigenvector (isolated eigenvalue), '
             'l = (U + Z)/sqrt2, n = (U - Z)/sqrt2, m = (e_1 + i e_2)/sqrt2 with e_1, e_2 the x, y eigenvectors',
    'rays': 'L = U + u-hat, u-hat = (0, +-sin th, +-cos th), cos th = (1 - tau^2)/(1 + tau^2); screen leg '
            'm_L = (e_1 + i b)/sqrt2 orthogonal to U and u-hat; bending = |g(m_L, nabla_L L)|, '
            'shear = |g(m_L, nabla_{m_L} L)|; largest over the four rays; leading term in tau',
    "frame l'": "l' = l + zbar m + z mbar + |z|^2 n, m' = m + z n, z = +-i tau (near pair; far pair in the frame "
                "(n, l, mbar, m)); bending g(m', nabla_l' l'), shear g(m', nabla_m' l'); l' = ((1 + tau^2)/sqrt2) L",
}
print('conventions:', json.dumps(conv, indent=1))
print(verdict)
print('python', sys.version)
print('sympy', sp.__version__)
print('run time %.1f s' % (time.time() - T0))
out = {'verdict': verdict, 'mutate': MUTATE, 'conventions': conv, 'results': res, 'python': sys.version,
       'sympy': sp.__version__, 'run_time_seconds': round(time.time() - T0, 1)}
here = os.path.dirname(os.path.abspath(__file__))
fn = os.path.join(here, 'bridge_families.json') if MUTATE is None else \
    os.path.join(os.getcwd(), 'bridge_families-MUTATE-%s.json' % MUTATE)
with open(fn, 'w', encoding='utf-8') as fh:
    json.dump(out, fh, indent=1, sort_keys=True, default=str)
    fh.write('\n')
sys.exit(0 if ok_all else 1)
