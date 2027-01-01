import Mathlib
/-!
# LT24: the Ferrando-Saez difference identity H2 with the index sums kept (statements)

Lane gsw-lt24-lean-ferrando-saez-identity-with-index-sums-b-20261020 (authoring script `near-typeD/phase15/lt24/src/gen_lt24.py`).
Follow-up to LT22. LT22 wrote the objects as collected linear forms in the 24 connection symbols; here every object is a finite sum
over the frame indices `Fin 4`, built from the 24 symbols exactly as `near-typeD/phase15/fs1/fs1_symbolic.py` Part A builds it:

* `wl c a b d` = omega_{ab}(d) = e_b . nabla_d e_a, the 4x4x4 array of connection coefficients, antisymmetric in (a, b) BY CONSTRUCTION:
  only the 24 symbols `w{a}{b}{d}` (a < b) occur, the entries with a > b are their negatives, the diagonal is 0.
* `wu c a b d` = omega_a^b(d) = sum_f etaI b f * wl c a f d (index raised with eta = diag(1,-1,-1,-1)).
* `U c i a b` = components of FS's self-dual 2-form U_i, i = 1,2,3 (the eigenbivectors); `Ubuilt` is the same object built from
  theta^0 ^ theta^i and the FS Hodge star (U_i = (1/s)(A - I *_FS A), A = theta^0 ^ theta^i, g_FS = -eta, eta_FS = -eps), and
  `U_build1/2/3` in Proofs.lean prove that table = construction.
* `Uapp c i x a` = U_i(x)_a = sum_b sum_d U_ab g_FS^(bd) x_d; `nablaU` = (nabla_d U_i)_{ab}; `dU c i g` = (delta U_i)_g =
  -sum_{d,e} g_FS^(de) (nabla_d U_i)_{eg}; `lamFS c i a` = lambda_i = U_i(delta U_i), component a.
* The branch tetrad of branch (i,j,k): l, n = (e_0 +- e_i)/s, m, mbar = (e_j -+ I e_k)/s with a free scalar `Conn.s` (the hypothesis
  `s ^ 2 = 2` is a hypothesis of the theorems in Proofs.lean, never used in a definition); `low` lowers with eta.
* NP spin coefficients through the same array: `kapNP` = m^a l^b nabla_b l_a, `sigNP` = m^a m^b nabla_b l_a,
  `nuNP` = -mbar^a n^b nabla_b n_a, `lamNP` = -mbar^a mbar^b nabla_b n_a (CONVENTIONS l.13), each a double sum (`sc`).
* The branch covector `bC c i j k a` = lamNP n_a - sigNP l_a - nuNP mbar_a + kapNP m_a (components (lambda, -sigma, nu, -kappa)).
* `H2stmt c i j k` : for all components a, bC = -(lamFS j - lamFS k).

Model: the complex numbers (the identity is a polynomial identity in the 24 symbols; the symbols are real in fs1, complex here is the
stronger statement). No definition here is a collected or pre-expanded form.
-/

noncomputable section

namespace GSWeyl.LT24

/-- the 24 connection symbols w_abd = e_b . nabla_d e_a (a < b) at a point, and the scalar `s` standing for sqrt 2. -/
structure Conn where
  w010 : ℂ
  w011 : ℂ
  w012 : ℂ
  w013 : ℂ
  w020 : ℂ
  w021 : ℂ
  w022 : ℂ
  w023 : ℂ
  w030 : ℂ
  w031 : ℂ
  w032 : ℂ
  w033 : ℂ
  w120 : ℂ
  w121 : ℂ
  w122 : ℂ
  w123 : ℂ
  w130 : ℂ
  w131 : ℂ
  w132 : ℂ
  w133 : ℂ
  w230 : ℂ
  w231 : ℂ
  w232 : ℂ
  w233 : ℂ
  s : ℂ

/-- the connection-coefficient array omega_{ab}(d) = e_b . nabla_d e_a, lower indices, index order (a, b, d). It is built from the 24
symbols only: for a < b the entry is the symbol `w{a}{b}{d}`, for a > b it is minus the symbol `w{b}{a}{d}`, the diagonal is 0. -/
def wl (c : Conn) : Fin 4 → Fin 4 → Fin 4 → ℂ :=
  ![ ![ ![0, 0, 0, 0], ![c.w010, c.w011, c.w012, c.w013], ![c.w020, c.w021, c.w022, c.w023], ![c.w030, c.w031, c.w032, c.w033] ],
     ![ ![-c.w010, -c.w011, -c.w012, -c.w013], ![0, 0, 0, 0], ![c.w120, c.w121, c.w122, c.w123], ![c.w130, c.w131, c.w132, c.w133] ],
     ![ ![-c.w020, -c.w021, -c.w022, -c.w023], ![-c.w120, -c.w121, -c.w122, -c.w123], ![0, 0, 0, 0], ![c.w230, c.w231, c.w232, c.w233] ],
     ![ ![-c.w030, -c.w031, -c.w032, -c.w033], ![-c.w130, -c.w131, -c.w132, -c.w133], ![-c.w230, -c.w231, -c.w232, -c.w233], ![0, 0, 0, 0] ] ]

/-- eta = diag(1,-1,-1,-1) (ours). -/
def eta : Fin 4 → Fin 4 → ℂ := ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]

/-- the inverse of eta (the same matrix). -/
def etaI : Fin 4 → Fin 4 → ℂ := ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]

/-- g_FS = -eta. -/
def gFS : Fin 4 → Fin 4 → ℂ := ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- g_FS^(-1) = -eta^(-1). -/
def gFSi : Fin 4 → Fin 4 → ℂ := ![![-1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- the standard basis: `E i a` = a-th component of e_i. -/
def E : Fin 4 → Fin 4 → ℂ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- omega_a^b(d) = sum_f etaI b f * omega_{af}(d). -/
def wu (c : Conn) (a b d : Fin 4) : ℂ := ∑ f, etaI b f * wl c a f d

/-- FS self-dual 2-forms U_i (i = 1,2,3; the row i = 0 is 0), components U_{ab}: the eigenbivectors,
U_i = (1/sqrt2)(theta^0 ^ theta^i - I *_FS(theta^0 ^ theta^i)) with 1/sqrt2 = s/2. -/
def U (c : Conn) : Fin 4 → Fin 4 → Fin 4 → ℂ :=
  ![ ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
     ![![0, -c.s/2, 0, 0], ![c.s/2, 0, 0, 0], ![0, 0, 0, Complex.I*c.s/2], ![0, 0, -Complex.I*c.s/2, 0]],
     ![![0, 0, -c.s/2, 0], ![0, 0, 0, -Complex.I*c.s/2], ![c.s/2, 0, 0, 0], ![0, Complex.I*c.s/2, 0, 0]],
     ![![0, 0, 0, -c.s/2], ![0, 0, Complex.I*c.s/2, 0], ![0, -Complex.I*c.s/2, 0, 0], ![c.s/2, 0, 0, 0]] ]

/-- theta^a = g_FS(e_a, .). -/
def theta (a : Fin 4) : Fin 4 → ℂ := fun b => gFS a b

/-- (u ^ v)_{ab} = u_a v_b - u_b v_a. -/
def wedge (u v : Fin 4 → ℂ) (a b : Fin 4) : ℂ := u a * v b - u b * v a

/-- the Levi-Civita symbol eps_{abcd} (eps_0123 = +1) as the Vandermonde product of the index values divided by 12. -/
def eps4 (a b c d : Fin 4) : ℂ :=
  (((b : ℕ) : ℂ) - (a : ℕ)) * (((c : ℕ) : ℂ) - (a : ℕ)) * (((d : ℕ) : ℂ) - (a : ℕ)) *
    (((c : ℕ) : ℂ) - (b : ℕ)) * (((d : ℕ) : ℂ) - (b : ℕ)) * (((d : ℕ) : ℂ) - (c : ℕ)) / 12

/-- the FS Hodge dual of a 2-form: (*_FS X)_{ab} = (1/2) sum_{e,f} eta_FS_{abef} g_FS^(ee) g_FS^(ff) X_{ef}, eta_FS = -eps. -/
def starFS (X : Fin 4 → Fin 4 → ℂ) (a b : Fin 4) : ℂ :=
  (1 / 2) * ∑ e, ∑ f, (-eps4 a b e f) * gFSi e e * gFSi f f * X e f

/-- U_i built from the definition: (A - I *_FS A) / s with A = theta^0 ^ theta^i. -/
def Ubuilt (c : Conn) (i a b : Fin 4) : ℂ :=
  (wedge (theta 0) (theta i) a b - Complex.I * starFS (wedge (theta 0) (theta i)) a b) / c.s

/-- the contraction U(x)_a = sum_b sum_d U_{ab} g_FS^(bd) x_d. -/
def Uapp (c : Conn) (i : Fin 4) (x : Fin 4 → ℂ) (a : Fin 4) : ℂ := ∑ b, ∑ d, U c i a b * gFSi b d * x d

/-- (nabla_d U_i)_{ab} = - omega_a^f(d) U_{fb} - omega_b^f(d) U_{af}  (constant frame components). -/
def nablaU (c : Conn) (i d a b : Fin 4) : ℂ := -(∑ f, wu c a f d * U c i f b) - ∑ f, wu c b f d * U c i a f

/-- (delta U_i)_g = - sum_{d,e} g_FS^(de) (nabla_d U_i)_{eg}. -/
def dU (c : Conn) (i g : Fin 4) : ℂ := -(∑ d, ∑ e, gFSi d e * nablaU c i d e g)

/-- the Ferrando-Saez one-form lambda_i = U_i(delta U_i), component a. -/
def lamFS (c : Conn) (i a : Fin 4) : ℂ := Uapp c i (dU c i) a

/-- l^a = (e_0 + e_i)/s. -/
def lv (c : Conn) (i a : Fin 4) : ℂ := (E 0 a + E i a) / c.s
/-- n^a = (e_0 - e_i)/s. -/
def nv (c : Conn) (i a : Fin 4) : ℂ := (E 0 a - E i a) / c.s
/-- m^a = (e_j - I e_k)/s. -/
def mv (c : Conn) (j k a : Fin 4) : ℂ := (E j a - Complex.I * E k a) / c.s
/-- mbar^a = (e_j + I e_k)/s. -/
def mbv (c : Conn) (j k a : Fin 4) : ℂ := (E j a + Complex.I * E k a) / c.s

/-- lowering with eta: (low v)_a = sum_b eta_ab v^b. -/
def low (v : Fin 4 → ℂ) (a : Fin 4) : ℂ := ∑ b, eta a b * v b

/-- (nabla_d u)_a = - omega_a^f(d) u_f for a constant one-form u. -/
def nablaV (c : Conn) (u : Fin 4 → ℂ) (d a : Fin 4) : ℂ := -(∑ f, wu c a f d * u f)

/-- sgn * X^a Y^b (nabla_b u)_a. -/
def sc (c : Conn) (X Y u : Fin 4 → ℂ) (sgn : ℂ) : ℂ := sgn * ∑ a, ∑ b, X a * Y b * nablaV c u b a

/-- NP kappa = m^a l^b nabla_b l_a on the branch (i,j,k). -/
def kapNP (c : Conn) (i j k : Fin 4) : ℂ := sc c (mv c j k) (lv c i) (low (lv c i)) 1
/-- NP sigma = m^a m^b nabla_b l_a. -/
def sigNP (c : Conn) (i j k : Fin 4) : ℂ := sc c (mv c j k) (mv c j k) (low (lv c i)) 1
/-- NP nu = -mbar^a n^b nabla_b n_a. -/
def nuNP (c : Conn) (i j k : Fin 4) : ℂ := sc c (mbv c j k) (nv c i) (low (nv c i)) (-1)
/-- NP lambda = -mbar^a mbar^b nabla_b n_a. -/
def lamNP (c : Conn) (i j k : Fin 4) : ℂ := sc c (mbv c j k) (mbv c j k) (low (nv c i)) (-1)

/-- the branch covector b_a = lambda n_a - sigma l_a - nu mbar_a + kappa m_a (SM eq:sf-bth), branch (i,j,k). -/
def bC (c : Conn) (i j k a : Fin 4) : ℂ :=
  lamNP c i j k * low (nv c i) a - sigNP c i j k * low (lv c i) a - nuNP c i j k * low (mbv c j k) a + kapNP c i j k * low (mv c j k) a

/-- H2 on the branch (i,j,k) (cyclic): b_i = -(lambda^FS_j - lambda^FS_k), all four components. -/
def H2stmt (c : Conn) (i j k : Fin 4) : Prop := ∀ a : Fin 4, bC c i j k a = -(lamFS c j a - lamFS c k a)

end GSWeyl.LT24

end
