import Mathlib

/-!
# LT26: reduction of the tensor defining system to the eigenframe form (statements)

Lane gsw-lt26-lean-tensor-system-to-eigenframe-reduction-20261023.  Certificate of the step LT25 left outside Lean
(`near-typeD/phase15/lt25/LT25-NOTE.md`, "what the certificate proves"): the tensor defining system
  nabla_a D*^a_bcd = S_a C*^a_bcd + T_a D*^a_bcd
reduces, on the eigenframe, to fs1's eigenframe form  Y_k + mu_k S + d_k T = 0  (k = 1,2,3).

## The model (frame components at one point)
* Field `K` with `CharZero K`, containing an element `i` with `i * i = -1` (field `Model.i`, `Model.hi`): the self-dual
  2-forms need it.  `K = C` is the case of the physics; nothing else is assumed.
* An orthonormal tetrad with our metric `eta = diag(1,-1,-1,-1)` (`eta`), eps_0123 = +1.
* The self-dual basis `Uh k` (k = 0,1,2 stand for the eigen-indices 1,2,3), lower indices: `Uh = sqrt2 * U` with `U` the
  Ferrando-Saez 2-forms U_i = (theta^0 ^ theta^i - i *_FS(theta^0 ^ theta^i))/sqrt2 of fs1_symbolic.py Part A
  (`theta^a = g_FS(e_a, .)`, `g_FS = -eta`, `eta_FS = -eps`), written out as the explicit entries; the lemmas
  `Uh_orth` and `Uh_selfdual` in Proofs.lean check orthogonality (<Uh_j, Uh_k> = -4 delta_jk) and self-duality.
* A generic metric connection: `Model.w a b c` (any array; only its antisymmetric part `om` enters), `om a b c` =
  omega_ab(c) = e_b . nabla_c e_a.  Covariant derivative of constant frame components by the Leibniz rule (`nabU`).
* C* and D* are the diagonal operators with eigenvalues `mu k` (mu_3 = -mu_1 - mu_2) and `dval k` = 16 I - (3/2) mu_k^2
  on the basis: `Cst a b c d = -(1/4) sum_k mu_k Uh_k(ab) Uh_k(cd)`, `Dst` likewise.  The constant -1/4 is fixed by the
  eigenvalue condition `Cst_eigen` / `Dst_eigen` (C*_ab^cd Z_cd = mu Z_ab) and agrees with fs1 row 9 (calW = -C*/2).
* `lam k` = lambda_k = U_k(delta U_k), the Ferrando-Saez one-forms, defined literally from nabla U (fs1 Part A:
  `delta U = -tr nabla U`, `U(x)_a = U_ab g_FS^{bc} x_c`).
* The tensor equation `tensorEq b p q` = (nabla_a D*^a_{bpq}) - S_a C*^a_{bpq} - T_a D*^a_{bpq}, 64 components (b,p,q).
  The gradient of the eigenvalues is the data `dm1, dm2` (and `dm3 = -dm1 - dm2`, mu_3 = -mu_1 - mu_2 built in).

## The eigenframe equations (component form, same atom names as LT25)
`Sym K` is ONE component of each covector (mu1 mu2 l1 l2 l3 dm1 dm2 dm3 S T); `hypE1/2/3` are typed here independently
of LT25 (no import): Y_k + mu_k S + d_k T = 0 with the fs1 transcription of Y_k, d_k, ddk.  `lt26_compare.py` compares
them polynomially with LT25's `hypE1/2/3`.

## Statements
`TensorSystem m` (all 64 components of the tensor equation vanish) and `EigenframeSystem m` (for every covector
component e the three equations hypE1, hypE2, hypE3 hold on `slice m e`); the theorem `tensor_system_iff_eigenframe`
(Proofs.lean) says they are equivalent; `tensorEq_diag`: the 16 components with p = q vanish identically.
-/

namespace GSWeyl.LT26

/-- one component of each covector of the eigenframe equations (same atoms as LT25's `Sym`, without b1 b2 b3) -/
structure Sym (K : Type*) where
  mu1 : K
  mu2 : K
  l1 : K
  l2 : K
  l3 : K
  dm1 : K
  dm2 : K
  dm3 : K
  S : K
  T : K

structure Model (K : Type*) [Field K] where
  i : K
  hi : i * i = -1
  mu1 : K
  mu2 : K
  w : Fin 4 → Fin 4 → Fin 4 → K
  dm1 : Fin 4 → K
  dm2 : Fin 4 → K
  S : Fin 4 → K
  T : Fin 4 → K

variable {K : Type*} [Field K]

/-! ### The eigenframe equations Y_k + mu_k S + d_k T = 0 (fs1_symbolic.py Part B, transcribed) -/

def mu3 (c : Sym K) : K := -c.mu1 - c.mu2
def ssum (c : Sym K) : K := c.mu1 ^ 2 + c.mu2 ^ 2 + mu3 c ^ 2
def Iv (c : Sym K) : K := ssum c / 32
def d1 (c : Sym K) : K := 16 * Iv c - (3 / 2) * c.mu1 ^ 2
def d2 (c : Sym K) : K := 16 * Iv c - (3 / 2) * c.mu2 ^ 2
def d3 (c : Sym K) : K := 16 * Iv c - (3 / 2) * mu3 c ^ 2
def dsum (c : Sym K) : K := 2 * (c.mu1 * c.dm1 + c.mu2 * c.dm2 + mu3 c * c.dm3)
def dd1 (c : Sym K) : K := dsum c / 2 - 3 * c.mu1 * c.dm1
def dd2 (c : Sym K) : K := dsum c / 2 - 3 * c.mu2 * c.dm2
def dd3 (c : Sym K) : K := dsum c / 2 - 3 * mu3 c * c.dm3
def Y1 (c : Sym K) : K := -dd1 c + (d2 c + d3 c - 2 * d1 c) * c.l1 + (d2 c - d3 c) * (c.l2 - c.l3)
def Y2 (c : Sym K) : K := -dd2 c + (d1 c + d3 c - 2 * d2 c) * c.l2 + (d1 c - d3 c) * (c.l1 - c.l3)
def Y3 (c : Sym K) : K := -dd3 c + (d1 c + d2 c - 2 * d3 c) * c.l3 + (d1 c - d2 c) * (c.l1 - c.l2)

/-- the defining system in the eigenframe form of fs1 -/
def hypE1 (c : Sym K) : Prop := Y1 c + c.mu1 * c.S + d1 c * c.T = 0
def hypE2 (c : Sym K) : Prop := Y2 c + c.mu2 * c.S + d2 c * c.T = 0
def hypE3 (c : Sym K) : Prop := Y3 c + mu3 c * c.S + d3 c * c.T = 0

/-- left-hand side of the k-th eigenframe equation (k = 0,1,2 for the eigen-indices 1,2,3) -/
def Fe (k : Fin 3) (c : Sym K) : K :=
  match k with
  | 0 => Y1 c + c.mu1 * c.S + d1 c * c.T
  | 1 => Y2 c + c.mu2 * c.S + d2 c * c.T
  | 2 => Y3 c + mu3 c * c.S + d3 c * c.T

/-! ### The tensor model -/

/-- diagonal of the frame metric eta = diag(1,-1,-1,-1) (its own inverse) -/
def eta (a : Fin 4) : K := if a = 0 then 1 else -1

/-- the self-dual basis Uh_k = sqrt2 * U_k (lower indices), k = 0,1,2 for the eigen-indices 1,2,3 -/
def Uh (i : K) : Fin 3 → Fin 4 → Fin 4 → K
  | 0, 0, 1 => -1
  | 0, 1, 0 => 1
  | 0, 2, 3 => i
  | 0, 3, 2 => -i
  | 1, 0, 2 => -1
  | 1, 1, 3 => -i
  | 1, 2, 0 => 1
  | 1, 3, 1 => i
  | 2, 0, 3 => -1
  | 2, 1, 2 => i
  | 2, 2, 1 => -i
  | 2, 3, 0 => 1
  | _, _, _ => 0

/-- eigenvalues mu_1, mu_2, mu_3 = -mu_1 - mu_2 of C* -/
def mu (m : Model K) : Fin 3 → K
  | 0 => m.mu1
  | 1 => m.mu2
  | 2 => -m.mu1 - m.mu2

/-- gradients d mu_k (covector components), d mu_3 = -d mu_1 - d mu_2 -/
def dmu (m : Model K) : Fin 3 → Fin 4 → K
  | 0, e => m.dm1 e
  | 1, e => m.dm2 e
  | 2, e => -m.dm1 e - m.dm2 e

def Ival (m : Model K) : K := (mu m 0 ^ 2 + mu m 1 ^ 2 + mu m 2 ^ 2) / 32
/-- d I (component e) by the chain rule -/
def dI (m : Model K) (e : Fin 4) : K := (mu m 0 * dmu m 0 e + mu m 1 * dmu m 1 e + mu m 2 * dmu m 2 e) / 16
/-- eigenvalue of D* on the basis element k: 16 I - (3/2) mu_k^2 -/
def dval (m : Model K) (k : Fin 3) : K := 16 * Ival m - (3 / 2) * mu m k ^ 2
/-- gradient (component e) of the D* eigenvalue d_k by the chain rule -/
def ddval (m : Model K) (k : Fin 3) (e : Fin 4) : K := 16 * dI m e - 3 * mu m k * dmu m k e

/-- omega_ab(c) = e_b . nabla_c e_a: the antisymmetric part of the array `w` (metric connection) -/
def om (m : Model K) (a b c : Fin 4) : K := (m.w a b c - m.w b a c) / 2
/-- omega_a^b(c) -/
def omu (m : Model K) (a b c : Fin 4) : K := eta b * om m a b c

/-- (nabla_e Uh_k)_{ab}: Leibniz rule on the constant frame components of Uh_k -/
def nabU (m : Model K) (k : Fin 3) (e a b : Fin 4) : K :=
  -(∑ x : Fin 4, omu m a x e * Uh m.i k x b) - ∑ x : Fin 4, omu m b x e * Uh m.i k a x

/-- delta Uh_k = -tr nabla Uh_k (FS, g_FS = -eta) -/
def delta (m : Model K) (k : Fin 3) (c : Fin 4) : K := ∑ d : Fin 4, eta d * nabU m k d d c
/-- lambda_k = U_k(delta U_k) (FS), written with Uh = sqrt2 U: U(x)_a = U_ab g_FS^{bc} x_c = -U_ab eta^{bc} x_c -/
def lam (m : Model K) (k : Fin 3) (a : Fin 4) : K := -(1 / 2) * ∑ b : Fin 4, Uh m.i k a b * eta b * delta m k b

/-- C*_{abcd}: diagonal operator with eigenvalues mu_k on the basis -/
def Cst (m : Model K) (a b p q : Fin 4) : K := (-1 / 4) * ∑ k : Fin 3, mu m k * Uh m.i k a b * Uh m.i k p q
/-- D*_{abcd}: diagonal operator with eigenvalues dval k on the basis -/
def Dst (m : Model K) (a b p q : Fin 4) : K := (-1 / 4) * ∑ k : Fin 3, dval m k * Uh m.i k a b * Uh m.i k p q
/-- (nabla_e D*)_{abpq}: Leibniz rule, the eigenvalue gradient `ddval` and the connection acting on the basis -/
def nabD (m : Model K) (e a b p q : Fin 4) : K :=
  (-1 / 4) * ∑ k : Fin 3, (ddval m k e * Uh m.i k a b * Uh m.i k p q + dval m k * nabU m k e a b * Uh m.i k p q
    + dval m k * Uh m.i k a b * nabU m k e p q)

/-- component (b,p,q) of  nabla_a D*^a_bpq - S_a C*^a_bpq - T_a D*^a_bpq  (a raised with eta) -/
def tensorEq (m : Model K) (b p q : Fin 4) : K :=
  (∑ a : Fin 4, eta a * nabD m a a b p q) - ∑ e : Fin 4, eta e * (m.S e * Cst m e b p q + m.T e * Dst m e b p q)

/-- the 64-component tensor defining system -/
def TensorSystem (m : Model K) : Prop := ∀ b p q : Fin 4, tensorEq m b p q = 0

/-- the covector components at index e, as one-component eigenframe data -/
def slice (m : Model K) (e : Fin 4) : Sym K :=
  { mu1 := m.mu1, mu2 := m.mu2, l1 := lam m 0 e, l2 := lam m 1 e, l3 := lam m 2 e,
    dm1 := m.dm1 e, dm2 := m.dm2 e, dm3 := -m.dm1 e - m.dm2 e, S := m.S e, T := m.T e }

/-- the three eigenframe equations for every covector component -/
def EigenframeSystem (m : Model K) : Prop := ∀ e : Fin 4, hypE1 (slice m e) ∧ hypE2 (slice m e) ∧ hypE3 (slice m e)

/-! ### Bookkeeping definitions used by the proofs -/

/-- the connection coefficient Gamma_k^j(e): nabla_e Uh_k = sum_j Gamma_k^j(e) Uh_j (read off at the entry (0, j+1)) -/
def Gam (m : Model K) (k j : Fin 3) (e : Fin 4) : K :=
  match j with
  | 0 => -nabU m k e 0 1
  | 1 => -nabU m k e 0 2
  | 2 => -nabU m k e 0 3

/-- coefficient of Uh_j(p,q) in the tensor equation component (b,p,q) -/
def Rcoef (m : Model K) (j : Fin 3) (b : Fin 4) : K :=
  (-1 / 4) * (∑ a : Fin 4, eta a * (ddval m j a * Uh m.i j a b + dval m j * nabU m j a a b
      + ∑ k : Fin 3, dval m k * Uh m.i k a b * Gam m k j a))
  + (1 / 4) * ∑ e : Fin 4, eta e * (m.S e * mu m j + m.T e * dval m j) * Uh m.i j e b

/-- the eigenframe equation k at covector component e, in the atoms of the tensor model -/
def Fk (m : Model K) (k : Fin 3) (e : Fin 4) : K :=
  let l := fun j => lam m j e
  let d := fun j => dval m j
  let dd := ddval m k e
  match k with
  | 0 => -dd + (d 1 + d 2 - 2 * d 0) * l 0 + (d 1 - d 2) * (l 1 - l 2) + mu m 0 * m.S e + d 0 * m.T e
  | 1 => -dd + (d 0 + d 2 - 2 * d 1) * l 1 + (d 0 - d 2) * (l 0 - l 2) + mu m 1 * m.S e + d 1 * m.T e
  | 2 => -dd + (d 0 + d 1 - 2 * d 2) * l 2 + (d 0 - d 1) * (l 0 - l 1) + mu m 2 * m.S e + d 2 * m.T e

end GSWeyl.LT26
