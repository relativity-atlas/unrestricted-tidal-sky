import Mathlib
import GSWeyl.LT25.Statements

/-!
# LT28: the renormalisation law of the defining system (statements)

Lane gsw-lt28-lean-renormalisation-law-of-the-defining-system-20261023.  Certificate of the law found by Q5Q10
(`near-typeD/phase15/q5q10/NOTE-Q5Q10.md` Sec. Q5 items 3-5).

Form chosen: the EIGENFRAME form of the defining system (the form of LT25, `hypE_k : Y_k + mu_k S + d_k T = 0`), not the
tensor system.  One component of each covector, over any field `K` with `CharZero K` (as LT25).  The data `c : Sym K` are
LT25's; the original system is literally LT25's `hypE1/2/3`.

* `YY1/2/3 e g l` : the eigenframe divergence operator for a self-dual operator with eigenvalues `e1 e2 e3`, eigenvalue gradient
  `g_k` and Ferrando-Saez one-forms `l1 l2 l3`: `YY1 = -g1 + (e2+e3-2 e1) l1 + (e2-e3)(l2-l3)`, etc.  LT25's `Y_k` is this operator
  at the eigenvalues `d_k = 16 I - (3/2) mu_k^2` of `D*` (`Y1_eq_YY`, Proofs.lean, by `rfl`).
* `hypC_k` : the vacuum Bianchi identity `nabla.C* = 0` in the same form (`YY_k` at the eigenvalues `mu_k` of `C*`).
* `Ren K` : the renormalisation data: `c`, scalars `a f`, components `da df` of their differentials, the pair `(Sp, Tp)`.
* `D*' = a D* + f C*` has eigenvalues `rd_k = a d_k + f mu_k` with gradients `rdd_k` by the Leibniz rule; `hypR_k` is the
  defining system of `D*'`: `YY_k(rd, rdd) + mu_k S' + rd_k T' = 0`.
* The law: `lawT = T + da/a`, `lawS = a S + df - f T - (f/a) da`.
* `dIv, dJv` : the formal differentials of `I`, `J` (chain rule from `dm1 dm2 dm3`); `Aco, Bco, Cco` : the coefficients of
  `S' = A S + B dI + C dJ`, `A = a - f I/(18 J)`.

Hypotheses are named in the theorems (Proofs.lean): `nva` (`a != 0`), `nvD` (`Delta != 0`, LT25), `nvJ` (`J != 0`, LT25),
`nvI` (`I != 0`, LT25; only for the degenerate member).  Nothing is hidden in a definition; no axiom.
-/

namespace GSWeyl.LT28

open GSWeyl.LT25

variable {K : Type*} [Field K]

/-- One component of every symbol of the renormalisation: the LT25 data `c` of the original system (`mu1 mu2`, `l1 l2 l3`,
`dm1 dm2 dm3`, `S`, `T`; the branch covectors `b1 b2 b3` are not used), the scalar `a`, `f` and the components `da`, `df` of
their differentials, and the pair `(Sp, Tp)` = (S', T') claimed to solve the system for `D*' = a D* + f C*`. -/
structure Ren (K : Type*) where
  c : Sym K
  a : K
  f : K
  da : K
  df : K
  Sp : K
  Tp : K

/-- The eigenframe divergence operator of fs1/LT25 for a self-dual operator with eigenvalues `e1 e2 e3`, in the form of
`Y_k` (LT25 `Y1 Y2 Y3` is the case `e = (d1, d2, d3)`, gradient `ddk`; `Y1_eq_YY` .. in Proofs.lean).  `g_k` is the gradient of
the k-th eigenvalue. -/
def YY1 (e1 e2 e3 g1 l1 l2 l3 : K) : K := -g1 + (e2 + e3 - 2 * e1) * l1 + (e2 - e3) * (l2 - l3)
def YY2 (e1 e2 e3 g2 l1 l2 l3 : K) : K := -g2 + (e1 + e3 - 2 * e2) * l2 + (e1 - e3) * (l1 - l3)
def YY3 (e1 e2 e3 g3 l1 l2 l3 : K) : K := -g3 + (e1 + e2 - 2 * e3) * l3 + (e1 - e2) * (l1 - l2)

/-- Vacuum Bianchi identity `nabla.C* = 0` in the eigenframe form: the operator `YY_k` applied to the eigenvalues
`mu1, mu2, mu3 = -mu1 - mu2` of `C*` with gradients `dm1, dm2, dm3` vanishes. -/
def hypC1 (c : Sym K) : Prop := YY1 c.mu1 c.mu2 (mu3 c) c.dm1 c.l1 c.l2 c.l3 = 0
def hypC2 (c : Sym K) : Prop := YY2 c.mu1 c.mu2 (mu3 c) c.dm2 c.l1 c.l2 c.l3 = 0
def hypC3 (c : Sym K) : Prop := YY3 c.mu1 c.mu2 (mu3 c) c.dm3 c.l1 c.l2 c.l3 = 0

/-- Eigenvalues of `D*' = a D* + f C*`: `a d_k + f mu_k` (`rd`), and their gradients by the Leibniz rule (`rdd`):
`d(a d_k + f mu_k) = a dd_k + d_k da + f dm_k + mu_k df`.  (`dd_k` is LT25's chain-rule gradient of `d_k`.) -/
def rd1 (r : Ren K) : K := r.a * d1 r.c + r.f * r.c.mu1
def rd2 (r : Ren K) : K := r.a * d2 r.c + r.f * r.c.mu2
def rd3 (r : Ren K) : K := r.a * d3 r.c + r.f * mu3 r.c
def rdd1 (r : Ren K) : K := r.a * dd1 r.c + d1 r.c * r.da + r.f * r.c.dm1 + r.c.mu1 * r.df
def rdd2 (r : Ren K) : K := r.a * dd2 r.c + d2 r.c * r.da + r.f * r.c.dm2 + r.c.mu2 * r.df
def rdd3 (r : Ren K) : K := r.a * dd3 r.c + d3 r.c * r.da + r.f * r.c.dm3 + mu3 r.c * r.df

/-- The defining system for the renormalised operator `D*'`: `Y'_k + mu_k S' + d'_k T' = 0` (k = 1, 2, 3). -/
def hypR1 (r : Ren K) : Prop :=
  YY1 (rd1 r) (rd2 r) (rd3 r) (rdd1 r) r.c.l1 r.c.l2 r.c.l3 + r.c.mu1 * r.Sp + rd1 r * r.Tp = 0
def hypR2 (r : Ren K) : Prop :=
  YY2 (rd1 r) (rd2 r) (rd3 r) (rdd2 r) r.c.l1 r.c.l2 r.c.l3 + r.c.mu2 * r.Sp + rd2 r * r.Tp = 0
def hypR3 (r : Ren K) : Prop :=
  YY3 (rd1 r) (rd2 r) (rd3 r) (rdd3 r) r.c.l1 r.c.l2 r.c.l3 + mu3 r.c * r.Sp + rd3 r * r.Tp = 0

/-- the hypothesis a != 0 (named; never built into a definition) -/
def nva (r : Ren K) : Prop := r.a ≠ 0

/-- The renormalisation law: `T' = T + d ln a`, `S' = a S + df - f T - (f/a) da`. -/
def lawT (r : Ren K) : K := r.c.T + r.da / r.a
def lawS (r : Ren K) : K := r.a * r.c.S + r.df - r.f * r.c.T - r.f / r.a * r.da

/-- Formal differentials `dI`, `dJ` (chain rule from `dm1 dm2 dm3`; `I = (mu1^2+mu2^2+mu3^2)/32`, `J = mu1 mu2 mu3/128`). -/
def dIv (c : Sym K) : K := dsum c / 32
def dJv (c : Sym K) : K := (c.dm1 * c.mu2 * mu3 c + c.mu1 * c.dm2 * mu3 c + c.mu1 * c.mu2 * c.dm3) / 128

/-- Coefficients of `S' = A S_N + B dI + C dJ` for `da = aI dI + aJ dJ`, `df = fI dI + fJ dJ`:
`A = a - f I/(18 J)`, `B = fI - (f/a) aI`, `C = fJ - f/(3 J) - (f/a) aJ`. -/
def Aco (r : Ren K) : K := r.a - r.f * Iv r.c / (18 * Jv r.c)
def Bco (r : Ren K) (aI fI : K) : K := fI - r.f / r.a * aI
def Cco (r : Ren K) (aJ fJ : K) : K := fJ - r.f / (3 * Jv r.c) - r.f / r.a * aJ

end GSWeyl.LT28
