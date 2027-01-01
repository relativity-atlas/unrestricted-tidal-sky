import Mathlib
import GSWeyl.LT25.Statements
import GSWeyl.LT26.Statements

/-!
# LT27: the composition tensor system -> eigenframe form -> dictionary (statements)

Lane gsw-lt27-lean-composition-tensor-system-to-dictionary-20261023.  LT26 proves (module `GSWeyl.LT26`) that the tensor
defining system `nabla_a D*^a_bcd = S_a C*^a_bcd + T_a D*^a_bcd` holds iff the three eigenframe equations hold for every
covector component; LT25 proves (module `GSWeyl.LT25`) the dictionary `S~ = G(zeta) b + d phi(zeta)` from the three eigenframe
equations (with H2 and the Bianchi relation as hypotheses).  The two modules type their atoms differently: LT26's `Sym` has 10
fields (no `b1 b2 b3`), LT25's `Sym` has 13.  This file states the identification of the atoms as an explicit proposition.

## The atom identification `ident m e c`
`c : GSWeyl.LT25.Sym K` is the LT25 atom tuple at the covector component `e` of the LT26 model `m`:
* `mu1 mu2` are the model's eigenvalues (LT25 and LT26 both put `mu3 = -mu1 - mu2`);
* `l1 l2 l3` are `lam m 0 e`, `lam m 1 e`, `lam m 2 e` (the one-forms lambda_k at component e);
* `dm1 dm2` are the components `m.dm1 e`, `m.dm2 e` of the eigenvalue gradients, and `dm3 = -dm1 - dm2`
  (LT26 builds this relation into its `slice`; LT25 treats `dm3` as an independent symbol; the relation is a conjunct of
  `ident`, hence an explicit hypothesis of the theorem);
* `S T` are the components `m.S e`, `m.T e`;
* `b1 b2 b3` (LT25 only) are left free by `ident`; their relation to `l` is LT25's hypothesis H2 (`hypb1-3`), which stays a
  hypothesis of the theorem.
The conjuncts mirror `GSWeyl.LT26.slice` field by field.

`toLT25 m e b1 b2 b3` is the tuple that satisfies `ident` (existence of an identified tuple: `ident_toLT25` in Proofs.lean).

## Statement (Proofs.lean)
`tensor_system_implies_dictionary`: the LT26 tensor system `TensorSystem m`, the identification, LT25's own hypotheses
(H2 `hypb1-3`, Bianchi `hypB1-3`, non-vanishing `nvI nvJ nvD nvz1-3`) imply LT25's conclusion `concl1 c /\ concl2 c /\ concl3 c`.
The three eigenframe equations `hypE1-3` are NOT hypotheses: they are derived from `TensorSystem m` by LT26.
-/

namespace GSWeyl.LT27

variable {K : Type*} [Field K]

/-- the identification of the LT25 atoms `c` with the LT26 model `m` at the covector component `e` (field by field as
`GSWeyl.LT26.slice`; `b1 b2 b3` are not constrained) -/
def ident (m : GSWeyl.LT26.Model K) (e : Fin 4) (c : GSWeyl.LT25.Sym K) : Prop :=
  c.mu1 = m.mu1 ∧ c.mu2 = m.mu2 ∧
  c.l1 = GSWeyl.LT26.lam m 0 e ∧ c.l2 = GSWeyl.LT26.lam m 1 e ∧ c.l3 = GSWeyl.LT26.lam m 2 e ∧
  c.dm1 = m.dm1 e ∧ c.dm2 = m.dm2 e ∧ c.dm3 = -m.dm1 e - m.dm2 e ∧
  c.S = m.S e ∧ c.T = m.T e

/-- an LT25 atom tuple satisfying `ident`, with the branch covector components `b1 b2 b3` chosen freely -/
def toLT25 (m : GSWeyl.LT26.Model K) (e : Fin 4) (b1 b2 b3 : K) : GSWeyl.LT25.Sym K :=
  { mu1 := m.mu1, mu2 := m.mu2,
    l1 := GSWeyl.LT26.lam m 0 e, l2 := GSWeyl.LT26.lam m 1 e, l3 := GSWeyl.LT26.lam m 2 e,
    dm1 := m.dm1 e, dm2 := m.dm2 e, dm3 := -m.dm1 e - m.dm2 e,
    b1 := b1, b2 := b2, b3 := b3, S := m.S e, T := m.T e }

end GSWeyl.LT27
