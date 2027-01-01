central-wave-trace-rate
=======================

What the script computes
The normal rate of the central wave trace Box q (q = Psi_2) on the static strict type-I seed
g = r^(-4/7) dt^2 - dr^2 - r^(6/7) dy^2 - r^(12/7) dv^2 in the stated frame, for the stated half-curl
(f_01 = f_23 = alpha, all other independent components zero) at r = 1. The paper prints the b-dependent part of
Box e and that of Box q (section "Realizing the six curvature variations in vacuum", subsection
"A wave reading one derivative later"). The script derives both scalar wave identities from the vacuum Newman-Penrose
Bianchi and Ricci identities in the registered symmetric transverse frame (Psi_1 = Psi_3 = 0, Psi_0 = Psi_4 = e),
so that Box q and Box e become functions of q, e, their frame derivatives and b = (lambda, -sigma, nu, -kappa).
It then applies the paper's variation delta_*(nabla_a b_c) = f_ac/2 and contracts with N = r^(2/7) d_t.

Checks made on the way
The Bianchi rows and the six Ricci identities used are verified on a boosted and twice null-rotated tetrad of the
seed in which all twelve spin coefficients are nonzero. On the seed, the spin coefficients obtained from the jet
and both derived wave traces equal the directly computed ones. The b-dependent part of the derived Box e equals
the one printed in the paper, and the derived rate of Box e reproduces the printed 1040/1029. The derived
b-dependent part of Box q is (2/(3q))(9q^2 - e^2) b.b = -(2q/3)(zeta^2 - 9) b.b, with no d zeta term and no
dependence on the conjugate of b.

Definitions the script spells out
The scalar wave operator Box f = D Delta f + Delta D f - delta deltabar f - deltabar delta f plus the divergence
terms of the tetrad legs; the vacuum Newman-Penrose Bianchi and Ricci identities (Newman and Penrose 1962) with
the spin-coefficient definitions of that paper; delta_*(nabla_a bbar_c) = conj(f)_ac/2 for the conjugate of b.
The paper cites these identities but does not print them.

The statement of the paper it supports
The Unrestricted Tidal Sky, appendix 'Realizing the six curvature variations in vacuum', subsection 'A wave
reading one derivative later':
    Equation~\eqref{eq:germ-wave} and the corresponding central scalar wave give \[
    \delta_\ast N(\Box e)=\frac{1040}{1029}\alpha,\qquad
    \delta_\ast N(\Box q)=\frac{80}{343}\alpha . \]

How to run it
From inside this folder: python3 central_wave_rate.py
It needs Python 3 with SymPy and nothing else, and reads no file. It prints the inputs, the computed values, the
values stated in the paper, AGREES or DIFFERS (the result of exact comparisons), and the Python and SymPy
versions, and writes central_wave_rate.json beside itself with the same content. The exit code is 0 exactly when
it prints AGREES.

Control
python3 central_wave_rate.py --mutate contracts f in the transposed slot (f_ca in place of f_ac). Both rates then
change sign, the script prints DIFFERS, exits with code 1, and writes central_wave_rate_mutated.json.

Versions of the reference run
Python 3.12.14 (main, Sep  3 2026, 03:46:19) [Clang 21.1.8 ]
SymPy 1.14.0

Run time
0.4 minutes (about 24 seconds) on the reference run
