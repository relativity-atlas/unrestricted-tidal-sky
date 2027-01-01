# FAITHFULNESS-LT28: what the statements of `GSWeyl.LT28` say (version 0.6)

## In plain words

The module `GSWeyl.LT28` states and proves, in Lean, a law about the defining system of the covector `S_N`: if the operator `D*` of the system is replaced by `a D* + f C*` (`a`, `f` scalar functions, `a` not zero), the solutions `(S, T)` of the system change by a fixed law, `T' = T + da/a` and `S' = a S + df - f T - (f/a) da`; the converse holds, so the solution of the renormalised system exists and is unique; `T` equals `(I/(18 J)) S_N + dJ/(3 J)`; and `S'` is `A S_N` plus a combination of `dI` and `dJ`, with `A = a - f I/(18 J)`. For the member `a = 1`, `f = 18 J/I` the factor `A` is zero and `S'` is a combination of `dI` and `dJ` only. All of this is proved at one point, in the eigenframe form of the defining system (the form of `GSWeyl.LT25`), over any field of characteristic 0. Nothing is an axiom, no `sorry` occurs, and all 12 theorems depend only on the three standard axioms (`check_axioms.sh`).

This file lists the statements. It is a list of what the Lean text says, written from the module's own documentation (the doc comments of `Statements.lean` and `Proofs.lean`); it makes no further claim. It does not say which sentence of the Letter a theorem serves, there is no `DICTIONARY.md` row for any of them, and no second reader has compared the statements with the Letter.

## The declarations (36: one structure, 23 definitions, 12 theorems)

| name | kind | line | what it says |
|---|---|---|---|
| `Ren` | structure | `Statements.lean:38` | the data of one renormalisation: the data `c` of `GSWeyl.LT25`, the scalars `a`, `f`, the components `da`, `df` of their differentials and the pair `(Sp, Tp)` claimed to solve the renormalised system |
| `YY1`, `YY2`, `YY3` | def | `Statements.lean:50`, `Statements.lean:51`, `Statements.lean:52` | the eigenframe divergence operator for given eigenvalues, eigenvalue gradient and one-forms (`Y1`, `Y2`, `Y3` of `GSWeyl.LT25` are the case of the eigenvalues of `D*`) |
| `hypC1`, `hypC2`, `hypC3` | def | `Statements.lean:56`, `Statements.lean:57`, `Statements.lean:58` | the vacuum Bianchi identity in the same form (`YY_k` at the eigenvalues `mu_k` of `C*` vanishes); a hypothesis, never built into a definition |
| `rd1`, `rd2`, `rd3` | def | `Statements.lean:62`, `Statements.lean:63`, `Statements.lean:64` | the eigenvalues `a d_k + f mu_k` of `D*' = a D* + f C*` |
| `rdd1`, `rdd2`, `rdd3` | def | `Statements.lean:65`, `Statements.lean:66`, `Statements.lean:67` | their gradients by the Leibniz rule: `a dd_k + d_k da + f dm_k + mu_k df` |
| `hypR1`, `hypR2`, `hypR3` | def | `Statements.lean:70`, `Statements.lean:72`, `Statements.lean:74` | the defining system of `D*'`: `YY_k(rd, rdd) + mu_k S' + rd_k T' = 0` |
| `nva` | def | `Statements.lean:78` | the hypothesis `a != 0`, as a named proposition |
| `lawT`, `lawS` | def | `Statements.lean:81`, `Statements.lean:82` | the law: `T + da/a` and `a S + df - f T - (f/a) da` |
| `dIv`, `dJv` | def | `Statements.lean:85`, `Statements.lean:86` | the formal differentials `dI`, `dJ` (chain rule from `dm1`, `dm2`, `dm3`) |
| `Aco`, `Bco`, `Cco` | def | `Statements.lean:90`, `Statements.lean:91`, `Statements.lean:92` | the coefficients of `S' = A S_N + B dI + C dJ`: `A = a - f I/(18 J)`, `B = fI - (f/a) aI`, `C = fJ - f/(3 J) - (f/a) aJ` |
| `Y1_eq_YY` | theorem | `Proofs.lean:33` | the eigenframe operator `Y1` of `GSWeyl.LT25` is `YY1` at the eigenvalues `d1`, `d2`, `d3` of `D*` (proved by `rfl`); likewise `Y2_eq_YY` and `Y3_eq_YY` |
| `Y2_eq_YY` | theorem | `Proofs.lean:34` | as `Y1_eq_YY`, for `Y2` |
| `Y3_eq_YY` | theorem | `Proofs.lean:35` | as `Y1_eq_YY`, for `Y3` |
| `elim_ST` | theorem | `Proofs.lean:38` | elimination of one unknown: from the three equations `y_k + mu_k S + d_k T = 0` (with the explicit eigenvalues `d_k` in `mu1`, `mu2`) follow `S * ((3/2) V) = ...` and `T * ((3/2) V) = ...`, where `V = (mu1 - mu2)(mu1 + 2 mu2)(2 mu1 + mu2)` |
| `renormalisation_law` | theorem | `Proofs.lean:55` | main law: from the original system (`hypE1/2/3` of `GSWeyl.LT25`), the Bianchi identity `hypC1/2/3`, the renormalised system `hypR1/2/3`, `a != 0` and `Delta != 0`, every solution `(S', T')` is `T' = T + da/a` and `S' = a S + df - f T - (f/a) da` |
| `renormalisation_law_converse` | theorem | `Proofs.lean:90` | the pair given by the law solves the renormalised system (needs only `a != 0`) |
| `renormalisation_law_iff` | theorem | `Proofs.lean:114` | the two directions together: under the original system, the Bianchi identity, `a != 0` and `Delta != 0`, `(S', T')` solves the renormalised system if and only if it is the law's pair |
| `T_relation` | theorem | `Proofs.lean:124` | `T = (I/(18 J)) S_N + dJ/(3 J)` in the eigenframe form, from the original system and the Bianchi identity (hypotheses `J != 0`, `Delta != 0`) |
| `renormalisation_S_form` | theorem | `Proofs.lean:177` | for `da = aI dI + aJ dJ` and `df = fI dI + fJ dJ`: `T' = T + da/a` and `S' = A S + B dI + C dJ` with explicit `A`, `B`, `C` (hypotheses `a != 0`, `J != 0`, `Delta != 0`) |
| `hypC_of_LT25` | theorem | `Proofs.lean:195` | the hypotheses `hypb1/2/3`, `hypB1/2/3` and `J != 0` of `GSWeyl.LT25` give the Bianchi identity `hypC1/2/3` used here |
| `degenerate_member` | theorem | `Proofs.lean:234` | the member `a = 1`, `f = 18 J/I` (so `A = 0`): `T'' = T` and `S'' = (12/I) dJ - (18 J/I^2) dI` (adds `I != 0`; the hypothesis on `df` is the expanded form `df = -(18 J/I^2) dI + (18/I) dJ`, which is the intended reading) |
| `nonvacuous` | theorem | `Proofs.lean:257` | non-vacuity: for every datum satisfying the Bianchi identity with `V != 0` (that is `Delta != 0`) the original system has a solution `(S, T)`; the hypotheses are jointly satisfiable |

The line is the line of the definition in `GSWeyl/LT28/Statements.lean` or of `theorem NAME` in `GSWeyl/LT28/Proofs.lean`, generated from the files of this package.

## Hypotheses

Every hypothesis is a named argument of the theorem, none is hidden in a definition: `nva` (`a != 0`), `nvD` (`Delta != 0`, the definition of `GSWeyl.LT25`), `nvJ` (`J != 0`), `nvI` (`I != 0`, only in `degenerate_member`). The main law uses only `a != 0` and `Delta != 0` (no `I`, no `J`). The proof of the main law: the combination `hypR_k - a hypE_k - f hypC_k` equals `mu_k U + d_k W` with `U = S' - a S - df + f T'` and `W = a T' - da - a T`; the three equations give `U V = 0` and `W V = 0`, and `Delta = V^2/16384`, so `U = W = 0` where `Delta` is not zero.

## What is not in Lean

- The setting is one point, one component of each covector, with formal gradients: the same setting and limits as `GSWeyl.LT25`. The gradients of the eigenvalues of `D*'` are defined by the Leibniz rule; they are not derived from a manifold.
- The form is the eigenframe form, not the tensor system. The tensor system for `D* + f C*` is not in Lean. `GSWeyl.LT26` (tensor system versus eigenframe form) fixes the eigenvalues of `D*` and does not cover `D*'`; `GSWeyl.LT28` does not import `GSWeyl.LT26` or `GSWeyl.LT27`, only `GSWeyl.LT25.Statements`.
- `T_relation` is proved here in the eigenframe form from the system and the Bianchi identity; the tensor-level relation is not proved in Lean.
- "Holomorphic in `dI`, `dJ`": the coefficients `aI`, `aJ`, `fI`, `fJ` are arbitrary elements of the field (there is no notion of holomorphy in Lean); the statement is `S' = A S + B dI + C dJ` with explicit `B`, `C`. `dI` and `dJ` are the formal chain-rule differentials of `I` and `J` from `dm1`, `dm2`, `dm3`; `dm3` is a free symbol as in `GSWeyl.LT25`.
- Not formalised: the statement that the admissible freedom of the defining operator is exactly `a D* + f C*`, the fourth-power scaling of the 8 x 8 minor (its eigenframe counterpart is that `Delta` is not zero for `D*'` exactly when it is not zero for `D*`, used in `renormalisation_law_iff`), the condition `Lambda` not zero, and the invariance table of the Letter beyond the algebraic law.
- The vacuum Bianchi identity `hypC_k` is a hypothesis of the theorems; `hypC_of_LT25` bridges it to the hypotheses of `GSWeyl.LT25`.

## Counts

The module has 36 declarations (the structure, 23 definitions and 12 theorems above); `check_axioms.sh` prints the axioms of the 12 theorems, the structure and the definitions are not printed. The comments of the three files are a byte copy of the project's files and have not been cleaned of internal identifiers (see `README.md`).
