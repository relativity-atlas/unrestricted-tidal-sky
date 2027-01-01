# FAITHFULNESS-LT15: the `GSWeyl.LT15` Lean statements against the Letter sentence on integrating factors

## In plain language

The Letter ends its "Darboux class and the transfer" paragraph with one algebraic argument: if a nonvanishing function mu times the 1-form b equals the gradient df, then mu^2 times (db wedge db) is zero, so a nonzero db wedge db rules out such a mu. The module `GSWeyl.LT15` puts that argument into Lean and checks it by machine. The argument holds, and it holds under weaker assumptions than the Letter states: the unit (nonvanishing) assumption on mu is not needed to get mu^2 (db wedge db) = 0. It is needed for the last step (from "mu^2 times X is zero" to "X is zero"), and Lean proves that without it the conclusion is false (a concrete counterexample over the integers). What Lean does not cover: the numerical fact that db wedge db is nonzero for the actual b of the Letter (that stays an exact computation), the Darboux normal form, and the alternative one-line argument in the Supplemental Material (Sec. 2, last sentence of "Darboux class", via S wedge dS = 1/2 i_v(dS wedge dS)).

| Statement of the Letter | Lean | verdict |
|---|---|---|
| mu b = df gives mu db = - dmu wedge b | `mid_identity` (needs d d f = 0, as in `GSWeyl.LT12`) | SAME |
| mu^2 db wedge db = 0 | `sq_lemma` (with the unit) and `sq_lemma_nounit` (without) | SAME / LEAN-STRONGER |
| db wedge db != 0 excludes mu | `corollary` | LEAN-STRONGER |

Verdict counts over the 14 theorems: SAME 5, LEAN-STRONGER 3, LEAN-WEAKER 4, meta (not a Letter claim) 2. Hypothesis that turned out unused: `IsUnit mu` in `sq_lemma` (kept there, not deleted; `sq_lemma_nounit` is the same statement without it).

## Model (inherited unchanged from `GSWeyl.LT12`)

R is a commutative ring (functions or germs); `D : Fin 4 -> Derivation Z R R` are the four coordinate derivations; a 1-form is `Fin 4 -> R`, a 2-form is `Fin 4 -> Fin 4 -> R`; `w11 u v` is u wedge v, `d1 D S` is dS, `grad D f` is df, and `w22 X Y` is the single (0123) component of the 4-form X wedge Y. These definitions are NOT retyped: `GSWeyl.LT15` imports the module `GSWeyl.LT12.Statements`. d d f = 0 enters as the hypothesis `D a (D c f) = D c (D a f)`, as in `frob_integrating_factor_statement` of `GSWeyl.LT12`. "mu a unit" is `IsUnit mu` in R. The abstract setting "graded-commutative algebra with a derivation d of degree one, d^2 = 0" is not a structure of `GSWeyl.LT12`, which works with component tuples over a ring with four derivations; `GSWeyl.LT15` takes the `GSWeyl.LT12` setting as its main form and adds the abstract graded-commutative form as separate, labelled rows (11-14).

Model inputs (stated here, not proved in Lean): (i) the ring of C^1 or smooth functions on a small open set U around the point is such an R, and "mu != 0 of class C^1 near the point" means mu is a unit of that ring on a possibly smaller U (continuity: nonvanishing at the point gives nonvanishing nearby). (ii) f is C^2 automatically when mu is C^1 and b smooth (df = mu b is C^1), so the commuting second derivatives, which Lean takes as a hypothesis, are a consequence of the Letter's regularity. (iii) A 4-form on a 4-dimensional space has the one component (0123); `w22 X X` is it.

## Table

Letter locator: Sec. III, paragraph "Darboux class and the transfer to S~ and b", the sentence beginning "It also excludes an integrating factor"; the Supplemental Material, Sec. 2 "Darboux class", for the alternative argument.

| # | Lean theorem (statement definition; statement / proof position in this package) | Letter claim | verdict | difference | Lean covers | stays outside Lean | non-vacuity |
|---|---|---|---|---|---|---|---|
| 1 | `GSWeyl.LT15.w11_self` (`w11_self_statement`); `GSWeyl/LT15/Statements.lean:32` / `GSWeyl/LT15/Proofs.lean:24` | the step dμ ∧ dμ = 0 (odd degree) of the last sentence of the transfer paragraph (Letter Sec. III) | **SAME** | none: u wedge u = 0 for a 1-form in components | w11 m m a b = 0 for all a, b | nothing | no hypotheses |
| 2 | `GSWeyl.LT15.leibniz` (`leibniz_statement`); `GSWeyl/LT15/Statements.lean:36` / `GSWeyl/LT15/Proofs.lean:29` | the step d(μ b) = dμ ∧ b + μ db of the last sentence of the transfer paragraph (Letter Sec. III) | **SAME** | none; no commutation hypothesis needed | d1 D (mu b) = w11 (grad D mu) b + mu d1 D b, componentwise | nothing | no hypotheses |
| 3 | `GSWeyl.LT15.wedge_sq` (`wedge_sq_statement`); `GSWeyl/LT15/Statements.lean:41` / `GSWeyl/LT15/Proofs.lean:35` | the step (dμ ∧ b) ∧ (dμ ∧ b) = 0 of the last sentence of the transfer paragraph (Letter Sec. III) | **LEAN-STRONGER** | any two 1-forms m, b instead of m = d mu | w22 (m wedge b) (m wedge b) = 0 in every commutative ring | nothing | no hypotheses; the 4-dimensional index set is fixed |
| 4 | `GSWeyl.LT15.wedge_sq_grad` (`wedge_sq_grad_statement`); `GSWeyl/LT15/Statements.lean:45` / `GSWeyl/LT15/Proofs.lean:40` | the step (dμ ∧ b) ∧ (dμ ∧ b) = 0 of the last sentence of the transfer paragraph (Letter Sec. III) | **SAME** | none | the same with m = grad D mu | nothing | no hypotheses |
| 5 | `GSWeyl.LT15.mid_identity` (`mid_identity_statement`); `GSWeyl/LT15/Statements.lean:52` / `GSWeyl/LT15/Proofs.lean:46` | Letter Sec. III, transfer paragraph, last sentence: "gives $\mu\,db=-d\mu\wedge b$" | **SAME** | d d f = 0 is an explicit hypothesis (model input ii) | mu b = df and d d f = 0 give mu (db)_ac = - (dmu wedge b)_ac for all a, c | regularity: f is C^2 | satisfiable: R = Z[x0..x3], mu = 1, f = x0 (theorem `nonvac`) |
| 6 | `GSWeyl.LT15.sq_lemma_nounit` (`sq_lemma_nounit_statement`); `GSWeyl/LT15/Statements.lean:64` / `GSWeyl/LT15/Proofs.lean:57` | Letter Sec. III, transfer paragraph, last sentence: "$\mu^2\,db\wedge db=(d\mu\wedge b)\wedge(d\mu\wedge b)=0$" | **LEAN-STRONGER** | no unit / nonvanishing hypothesis on mu: the unit is not used to reach mu^2 (db wedge db) = 0; any ring | mu b = df, d d f = 0 give mu^2 w22 (db) (db) = 0 | the value of db wedge db for the actual b | as 5 |
| 7 | `GSWeyl.LT15.sq_lemma` (`sq_lemma_statement`); `GSWeyl/LT15/Statements.lean:58` / `GSWeyl/LT15/Proofs.lean:72` | the same sentence, with the nonvanishing of μ read as "μ is a unit" | **SAME** | the unit hypothesis is present as the Letter states it and is UNUSED in the proof (binder `_`); `sq_lemma_nounit` is the form without it | with `IsUnit mu`: mu^2 w22 (db) (db) = 0 | as 5 | as 5 (mu = 1 is a unit) |
| 8 | `GSWeyl.LT15.corollary` (`corollary_statement`); `GSWeyl/LT15/Statements.lean:70` / `GSWeyl/LT15/Proofs.lean:76` | Letter Sec. III, transfer paragraph, last sentence: a nonzero db ∧ db excludes an integrating factor of b | **LEAN-STRONGER** | hypothesis "w22 (db) (db) != 0 in R" is weaker than "nonzero value at a point" (a nonzero value at a point makes the element nonzero); conclusion: no unit mu and no f with mu b = df, d d f = 0 | the exclusion of a unit integrating factor in R | the nonvanishing of db wedge db for the actual b (exact computation); passing from a point to a neighbourhood U (model input i) | the hypothesis w22 (db) (db) != 0 is satisfiable: `cor_nounit_false` uses b = x0 dx1 + x2 dx3 over Z[x0..x3] with w22 = 2 |
| 9 | `GSWeyl.LT15.cor_nounit_false` (`cor_nounit_false_statement`); `GSWeyl/LT15/Statements.lean:83` / `GSWeyl/LT15/Proofs.lean:129` | meta: not a sentence of the Letter | n/a (meta) | the corollary WITHOUT the unit hypothesis is false at universe 0: R = Z[x0..x3], b = x0 dx1 + x2 dx3 (db wedge db = 2 != 0), mu = 0, f = 0 satisfy mu b = df, d d f = 0 | the unit hypothesis is NEEDED for the corollary | nothing | existential; the witness is in the proof (helper ring `R4`, derivations `D4`) |
| 10 | `GSWeyl.LT15.nonvac` (`nonvac_statement`); `GSWeyl/LT15/Statements.lean:87` / `GSWeyl/LT15/Proofs.lean:139` | meta: not a sentence of the Letter | n/a (meta) | existence of a ring, derivations, a unit mu, f, a nonzero b with mu b = df, d d f = 0 | the hypotheses of rows 5-8 are jointly satisfiable | nothing | existential |
| 11 | `GSWeyl.LT15.odd_sq_abstract` (`odd_sq_abstract_statement`); `GSWeyl/LT15/Statements.lean:94` / `GSWeyl/LT15/Proofs.lean:150` | the same argument in an abstract graded-commutative setting (odd-degree sign rules as hypotheses) | **LEAN-WEAKER** | the sign rules a a = 0 and a b + b a = 0 are hypotheses on two elements of a ring, not derived from a grading; no d | (a b)(a b) = 0 | the construction of the graded algebra of forms | satisfiable: a = e1, b = e2 in an exterior algebra (row 12) |
| 12 | `GSWeyl.LT15.ext_wedge_sq` (`ext_wedge_sq_statement`); `GSWeyl/LT15/Statements.lean:98` / `GSWeyl/LT15/Proofs.lean:158` | the same argument in an exterior algebra (pointwise) | **LEAN-WEAKER** | pointwise: Mathlib's exterior algebra of a module M over a commutative ring K, two vectors x, y (values of d mu and b at a point); d is not formalized | (iota x iota y)(iota x iota y) = 0 | d, the field of forms | any K, M, x, y |
| 13 | `GSWeyl.LT15.abstract_sq` (`abstract_sq_statement`); `GSWeyl/LT15/Statements.lean:104` / `GSWeyl/LT15/Proofs.lean:164` | the whole argument in an abstract algebra of forms with a derivation (as hypotheses) | **LEAN-WEAKER** | the algebra of forms is an arbitrary ring A; the facts mu db = - dm b, dm dm = 0, dm b + b dm = 0 are hypotheses; mu commutes with DB (degree zero) | mu^2 (DB DB) = 0 | that the forms of a manifold satisfy these hypotheses (rows 1-5 give them in components) | satisfiable (e.g. A = exterior algebra, mu = 0) |
| 14 | `GSWeyl.LT15.abstract_cor` (`abstract_cor_statement`); `GSWeyl/LT15/Statements.lean:109` / `GSWeyl/LT15/Proofs.lean:173` | the corollary in an abstract algebra of forms | **LEAN-WEAKER** | as 13; IsUnit mu in the ring A | DB DB = 0 | as 13 | as 13 |

## Dictionary (Letter objects -> Lean)

- mu b = df: `(forall a, mu * b a = D a f)`; d d f = 0: `(forall a c, D a (D c f) = D c (D a f))`
- d(mu b): `d1 D (fun a => mu * b a)`; dmu wedge b: `w11 (grad D mu) b`; mu db: `fun a c => mu * d1 D b a c`
- db wedge db: `w22 (d1 D b) (d1 D b)`; the product (dmu wedge b) wedge (dmu wedge b): `w22 (w11 (grad D mu) b) (w11 (grad D mu) b)`
- "mu != 0 of class C^1": `IsUnit mu` (model input i)
- unit dropped: `cor_nounit_statement` (false, `cor_nounit_false`); removing the unit from `corollary_statement` gives `cor_nounit_statement`, which is false

## Not covered by `GSWeyl.LT15`

- The nonvanishing of db wedge db for the actual b of the Letter on a branch (exact computation, `Q(i)[u]/(P)`).
- The Darboux normal form (Letter eq. darboux) and the transfer sentence on S~ (invariance under S -> hS + dk): other lemmas.
- The Supplemental Material's alternative argument for b (S wedge dS = 1/2 i_v (dS wedge dS)).
- The identification of smooth forms on a manifold with component tuples over a ring with four derivations (model inputs i-iii).
