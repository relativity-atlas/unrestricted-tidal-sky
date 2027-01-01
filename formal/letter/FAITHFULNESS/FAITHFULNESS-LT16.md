# Comparison table for `GSWeyl.LT16`: the Lean statements against their informal mathematical statements, and the Letter's definition of b

## In plain language

The module `GSWeyl.LT16` is not a claim of the Letter: the Letter defines the covector b (Sec. IV) and does not mention the Nijenhuis tensor.
The module treats this mathematics. For the almost-complex structure J on the null tetrad of a curvature branch, the Nijenhuis tensor N of J is
built, with fixed factors +-4, from the four spin coefficients kappa, sigma, nu, lambda only, and the Letter's covector b has exactly these four numbers
as its frame components, so N = 0 at a point iff b = 0 there. The module checks by machine the algebra of that statement: Lean computes N from its
definition (brackets of J-images of vectors), starting from the Newman-Penrose bracket table taken as an assumption, and proves the
dictionary tensor, the frame-free identity N = -2 (W1 x W1 - W2 x W2) . b, its inverse, and "b = 0 iff N = 0". What Lean does not do: compute the
bracket table from the definitions of the spin coefficients (an exact computation outside Lean), identify W1, W2 with
the Weyl eigen-2-forms, or say anything about integrability on open sets. The weakest point is the frame-free identity: Lean proves it as
an identity between component arrays in the null tetrad, not as a tensor identity independent of the tetrad.

The verdicts compare each Lean statement with the informal statement in the third column of the table; the Letter states none of them.

| Verdict | Count | Theorems |
|---|---|---|
| SAME | 10 | factor_cases, nij_tensorial, nij_frame, T1_frame, T1_named, T1_full, T1_b_components, T4_forward, T4_iff, T4_halves |
| LEAN-STRONGER | 4 | factor_abstract, nij_mixed, T4_back_inverse, T4_back_domain |
| LEAN-WEAKER | 5 | T2, T2_chain, T2_contractions, T3, T3_inv |
| meta (not an informal statement) | 3 | table_satisfiable, nonvac, metric_inverse |

Hypotheses that turned out UNUSED in a theorem (kept, not deleted): `i * i = -1` in `T2_contractions` (each side is linear in `i`, the
identity holds for every `i`); `hnoncomm`-style hypotheses do not occur. No other unused hypothesis (each of the eight table entries is the
sole source of its case in `T1_frame`; a mutation test changing the sign of entry `c 0 2 1 = -kappa` makes the proof fail, so that entry is used).

## Model (inherited from `GSWeyl.LT12`, with the additions of `GSWeyl.LT16`)

Inherited unchanged: from `GSWeyl.LT12.Statements`, `GSWeyl.LT16` uses `w11` (wedge of two
1-forms, `(u ^ v)_ab = u_a v_b - u_b v_a`) and the type `Derivation Z R R`. R is a commutative ring (complex functions or germs), a vector
or 1-form is `Fin 4 -> R`, a 2-form `Fin 4 -> Fin 4 -> R`, all in the frame components of the null tetrad in the order (l, n, m, mbar) =
(0, 1, 2, 3); frame metric g(l,n) = 1, g(m,mbar) = -1.

Added by `GSWeyl.LT16` (all in `GSWeyl/LT16/Statements.lean`):

- `jv i = ![-i, i, -i, i]`: J l = -i l, J n = i n, J m = -i m, J mbar = i mbar, `Jm` the diagonal action on component vectors.
- `lieBr D c U V`: the Lie bracket of component vectors in a non-holonomic frame, `[U,V]^C = sum_A (U^A D_A V^C - V^A D_A U^C) + sum U^A V^B c_AB^C`,
  with frame derivations `D A` and structure functions `c` (`[e_A, e_B] = sum_C c A B C e_C`).
- `nij i D c U V`: N from its definition, with the sign convention fixed in the Lean file, `N(U,V) = [JU,JV] - J[JU,V] - J[U,JV] - [U,V]`.
- `NPTable c kappa sigma nu lam`: the eight bracket components `c l m n = -kappa, c l m mbar = sigma, c n mbar l = nu, c n mbar m = -lam` and the four
  reversed ones (`c m l n = kappa, c m l mbar = -sigma, c mbar n l = -nu, c mbar n m = lam`): a HYPOTHESIS on `c`, never a proved fact.
- `bcov kappa sigma nu lam = ![lam, -sigma, nu, -kappa]` = (b(l), b(n), b(m), b(mbar)), the Letter's frame components, confirmed against
  the Letter (Sec. IV, line 198 of draft 0.56: "the frame components of $b$ on the null tetrad $(l,n,m,\bar m)$ are $(\lambda,-\sigma,\nu,-\kappa)$").
- `wV = l_flat ^ m_flat`, `wU = n_flat ^ mbar_flat`, `W1 = i (V - U)`, `W2 = V + U`, `W3 = l_flat ^ n_flat - m_flat ^ mbar_flat`,
  `lowerN` (first index lowered with g), `up2`, `rise2`, `contrN`, `invterm`, `Wdotb` the index gymnastics of the contractions.

Model inputs (stated, not proved in Lean): (i) `D A i = 0` and `i * i = -1`: the eigenvalues of J are constants (the factor lemma uses "j_A constant");
(ii) `c A A C = 0`: `[e_A, e_A] = 0`; it is not derivable from the table over a general ring, so it is a hypothesis in T1; (iii) the reversed-bracket
entries of the table are stated separately, not derived from antisymmetry; (iv) `(16 : R) != 0` / `t * 16 = 1` in the T4 and T3_inv directions
N = 0 => b = 0 (over C: true); (v) the same-eigenspace components of the table (the alpha, beta, gamma, epsilon, rho, mu, tau, pi parts, the
`l`/`m` components of `[l,m]` and the `n`/`mbar` components of `[n,mbar]`) are NOT assumed at all: N does not see them (factor 0 in the factor lemma);
(vi) the Letter's definition of b enters through its components `bcov` only.

## Table

The third column states the informal statement in words. Where it uses the Letter, the Letter's line is named (draft 0.56).

| # | Lean theorem | informal statement | verdict | difference | Lean covers | stays outside Lean | non-vacuity |
|---|---|---|---|---|---|---|---|
| 1 | `factor_abstract` | factor lemma: for U, V in one eigenspace, N(U,V) = -4 x (the other-eigenspace part of [U,V]) | **LEAN-STRONGER** | `br` is ANY operation homogeneous in each argument (no antisymmetry, no Jacobi, not necessarily a Lie bracket), over any module with linear J, `s*s = -1`; BUT the decomposition `br X Y = A + B` into the s- and (-s)-eigen parts is a hypothesis (over C it follows from J^2 = -1, dividing by 2) | `N(X,Y) = (-4) B` | existence of the decomposition (needs 2 invertible) | any module with `J = s` scalar, `br` = scalar multiplication-compatible map |
| 2 | `factor_cases` | factor table: -4, 0, 0 | **SAME** | none | `jA jB - jA jC - jB jC - 1` is -4 (jA=jB=s, jC=-s), 0 (all s), 0 (jA=-jB, any jC) | nothing | any ring with an `s`, `s*s = -1` (C) |
| 3 | `nij_tensorial` | since the j_A are constants, N is a tensor: N(e_A,e_B) = sum_C (jA jB - jA jC - jB jC - 1) c_AB^C e_C | **SAME** | the informal statement asserts tensoriality; Lean proves it in the model: the derivative terms of the bracket cancel because `jC^2 = -1` and `D A (jv C) = 0`; model inputs (i) | `N(U,V)^C = sum U^A V^B (factor) c_AB^C` for ALL component vectors | the passage from the model to vector fields on a manifold | satisfiable (row 11) |
| 4 | `nij_frame` | the factor lemma on frame vectors | **SAME** | none | `N(e_A,e_B)^C = (factor) c_AB^C` | nothing | as 3 |
| 5 | `nij_mixed` | N(l,n) = N(l,mbar) = N(m,n) = N(m,mbar) = 0 | **LEAN-STRONGER** | holds for EVERY structure-function array: no table, no diagonal hypothesis, Lean states that nothing is assumed | the eight mixed ordered pairs give 0 in all four components | nothing | as 3 |
| 6 | `T1_frame` | N(l,m) = 4 kappa n - 4 sigma mbar, N(n,mbar) = -4 nu l + 4 lambda m, mixed pairs 0, from the factor lemma and the bracket table | **SAME** | the bracket table is the hypothesis `NPTable`, plus `c A A C = 0`; also gives the reversed pairs N(m,l), N(mbar,n) | all 16 frame pairs of N equal `ndict` | computation of the table from the definitions of kappa, sigma, nu, lambda | row 11 |
| 7 | `T1_named` | the two named pairs of row 6 | **SAME** | vector form of 6 | `N(l,m) = ![0, 4 kappa, 0, -4 sigma]`, `N(n,mbar) = ![-4 nu, 0, 4 lam, 0]` | as 6 | row 11 (value ![0,4,0,-4] at kappa=sigma=1) |
| 8 | `T1_full` | N is fixed by these values (antisymmetry, tensoriality) | **SAME** | proved, not asserted | `N(U,V)^C = sum U^A V^B ndict A B C` for all U, V | as 6 | row 11 |
| 9 | `T1_b_components` | component table: g(N(l,m),l) = 4 kappa = -4 b(mbar), g(N(l,m),m) = 4 sigma = -4 b(n), g(N(n,mbar),n) = -4 nu = -4 b(m), g(N(n,mbar),mbar) = -4 lambda = -4 b(l); diagonal map (4, 4, -4, -4) | **SAME** | b enters by its frame components `bcov` (Letter Sec. IV, line 198 of draft 0.56), not by its geometric construction | the eight equalities in every ring | construction of b from the eigenform derivatives (the Letter's definition of b) | no hypotheses |
| 10 | `table_satisfiable` | meta | n/a | `NPTable (ctab ..)` and `ctab A A C = 0` hold in every ring for every kappa, sigma, nu, lambda | the hypotheses of rows 6-9 are consistent | nothing | existential |
| 11 | `nonvac` | meta | n/a | over C with zero derivations, `i = Complex.I`, `c = ctab 1 1 1 1`: hypotheses hold and `N(l,m) = ![0,4,0,-4] != 0` | T1 is not vacuous | nothing | existential |
| 12 | `metric_inverse` | meta (convention check) | n/a | `sum_B g_aB g^Bc = delta_ac` for the typed matrices | the raising matrix really is the inverse | nothing | no hypotheses |
| 13 | `T2` | N_abc = -2 (W1_ad W1_bc - W2_ad W2_bc) b^d | **LEAN-WEAKER** | an identity between component arrays in the null tetrad (all 64 components, any commutative ring with `i*i=-1`, for the dictionary tensor), not a tensor identity independent of the tetrad; W1, W2 are DEFINED from the tetrad (`i(l^m - n^mbar)`, `l^m + n^mbar`), not as the Weyl eigen-2-forms of C^* | the identity with all index placements, signs and factors | covariance under change of tetrad; identification of W1, W2 with Weyl eigenforms (an exact computation outside Lean) | row 11 for the dictionary tensor |
| 14 | `T2_chain` | rows 6 and 13 composed | **LEAN-WEAKER** | as 13; composition: definition of N, table hypotheses, then the identity | `N_abc` from the DEFINITION equals `-2(...) b^d` | as 13 | row 11 |
| 15 | `T2_contractions` | N_abc W1^bc = 8 W1_ad b^d, N_abc W2^bc = -8 W2_ad b^d, N_abc W3^bc = 0 | **LEAN-WEAKER** | the fourth line (N_abc Xbar^bc = 0 for anti-self-dual Xbar) is NOT formalised; tetrad components; hypothesis `i*i = -1` unused | three of the four lines | the anti-self-dual line; covariance | as 13 |
| 16 | `T3` | inversion b_e = (1/16)(W1_e^a N_abc W1^bc - W2_e^a N_abc W2^bc) | **LEAN-WEAKER** | stated without division: `16 b_e = ...` (no 1/16 in a general ring); tetrad components | polynomial identity | covariance | as 13 |
| 17 | `T3_inv` | same, with `t * 16 = 1` | **LEAN-WEAKER** | the explicit inverse as hypothesis; tetrad components | `b_e = t (...)` | covariance | `t = 1/16` in C |
| 18 | `T4_forward` | b = 0 => N = 0 | **SAME** | none | `b = 0` makes the dictionary tensor 0, every ring | nothing | trivial |
| 19 | `T4_back_inverse` | N = 0 => b = 0, with the explicit inverse | **LEAN-STRONGER** | every ring with `t * 16 = 1`, not only C | via T3_inv | open-set integrability | row 11 |
| 20 | `T4_back_domain` | same, over a ring without zero divisors | **LEAN-STRONGER** | any domain-like ring (`NoZeroDivisors`) with `(16:R) != 0` (model input iv) | via T3 | as 19 | row 11 |
| 21 | `T4_iff` | N_J = 0 at a point iff b = 0 at that point | **SAME** | N is the DEFINED tensor on all vectors (not only frame values), under the table; pointwise statement only | `(forall U V C, N(U,V)^C = 0) <-> (forall e, b e = 0)` | integrability (Newlander-Nirenberg / Frobenius needs N = 0 on an open set); Goldberg-Sachs corollary | row 11 |
| 22 | `T4_halves` | N(l,m) = 0 iff kappa = sigma = 0, N(n,mbar) = 0 iff nu = lambda = 0 (needs `t * 4 = 1`) | **SAME** | geometric reading (D- involutive iff l geodesic and shear-free) is not formalised | the algebra of the two halves | the geometric reading | trivial |

## Dictionary (informal object -> Lean)

kappa, sigma, nu, lambda -> `kappa sigma nu lam : R`; [e_A,e_B] = c_AB^C e_C -> `c A B C`; J -> `Jm i`; N -> `nij i D c`; N(e_A,e_B)^C -> `nijF i D c A B C`;
the dictionary N -> `ndict kappa sigma nu lam A B C`; N_abc = g(e_a, N(e_b,e_c)) -> `lowerN N a b c`; b -> `bcov kappa sigma nu lam`; b^d -> `braise (bcov ..) d`;
W1_ad b^d -> `Wdotb (W1 i) b a`; N_abc W^bc -> `contrN Nl W a`; W_e^a N_abc W^bc -> `invterm Nl W e`.

## Not covered by `GSWeyl.LT16`

- The computation of the commutator table from the definitions of the spin coefficients (exact linear algebra in 64 symbols, outside Lean).
- The identification of W1, W2, W3 with the self-dual Weyl eigen-2-forms of a branch and of J with i W3.
- Covariance of rows 13-17 under a change of null tetrad; the anti-self-dual contraction line.
- The geometric construction of b (the Letter's definition of b) and its evaluation at the witnesses.
- Integrability on open sets, Newlander-Nirenberg, the Goldberg-Sachs corollary (a later step, not part of this module).
