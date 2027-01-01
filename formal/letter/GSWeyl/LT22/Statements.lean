import Mathlib
/-!
# LT22: the Ferrando-Saez difference identity H2 as a polynomial identity (statements)

Lane gsw-lt22-lean-ferrando-saez-difference-identity-h2-20261020 (authoring script `near-typeD/phase15/lt22/src/gen_lt22_v1.py`).
Statement of fs1 hypothesis H2 (`near-typeD/phase15/fs1/FS1-DICTIONARY.md` Sec. 2): at a point of an orthonormal frame
e_0..e_3 (ours: eta = diag(1,-1,-1,-1), eps_0123 = +1) with a generic metric connection w_abc = e_b . nabla_c e_a (24 symbols,
antisymmetric in a, b), on the branch-i tetrad l = (e_0+e_i)/sqrt2, n = (e_0-e_i)/sqrt2, m = (e_j - i e_k)/sqrt2, (i,j,k) cyclic,
the components of the branch covector b (b_a = lambda n_a - sigma l_a - nu mbar_a + kappa m_a) equal
-(lambda^FS_j - lambda^FS_k), where lambda^FS_i = U_i(delta U_i), delta U = -g_FS^(de) nabla_d U_e, g_FS = -eta,
eta_FS = -eps, U_i = (1/sqrt2)(theta^0^theta^i - i *_FS(theta^0^theta^i)), U(x)_a = U_ab g_FS^(bc) x_c.

Model: the 24 symbols are the fields `w{a}{b}{c}` (a < b) of the structure `Conn`, with values in the complex numbers (a
commutative ring suffices; the symbols are REAL in fs1, the identity proved here is a polynomial identity over C, which is the
stronger statement). `Conn.s` models sqrt 2 and is constrained only by the hypothesis `s ^ 2 = 2` of the theorems in `Proofs.lean`.
Structure kept from fs1: named NP spin coefficients (`kap`, `sig`, `nu`, `lamNP`), the components of U_i (`U{i}_{ab}`),
delta U_i (`dU{i}_{c}`), lambda^FS_i (`lamFS{i}_{a}`) and b (`bC{i}_{a}`); the sums over frame indices are written out (zero terms
dropped, coefficients collected per connection symbol, NO use of s^2 = 2 or I^2 = -1 in the definitions).
-/

noncomputable section

namespace GSWeyl.LT22

/-- the 24 connection symbols w_abc = e_b . nabla_c e_a (a < b) at a point, and the scalar `s` standing for sqrt 2. -/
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

/-- NP spin coefficient kappa = m^a l^b nabla_b l_a on the branch-1 tetrad (CONV l.13). -/
def kap1 (c : Conn) : ℂ :=
  (c.s^3/8) * c.w020 + (c.s^3/8) * c.w021 + (-Complex.I*c.s^3/8) * c.w030 + (-Complex.I*c.s^3/8) * c.w031 + (c.s^3/8) * c.w120 + (c.s^3/8) * c.w121 + (-Complex.I*c.s^3/8) * c.w130 + (-Complex.I*c.s^3/8) * c.w131

/-- NP sigma = m^a m^b nabla_b l_a on branch 1. -/
def sig1 (c : Conn) : ℂ :=
  (c.s^3/8) * c.w022 + (-Complex.I*c.s^3/8) * c.w023 + (-Complex.I*c.s^3/8) * c.w032 + (Complex.I^2*c.s^3/8) * c.w033 + (c.s^3/8) * c.w122 + (-Complex.I*c.s^3/8) * c.w123 + (-Complex.I*c.s^3/8) * c.w132 + (Complex.I^2*c.s^3/8) * c.w133

/-- NP nu = -mbar^a n^b nabla_b n_a on branch 1. -/
def nu1 (c : Conn) : ℂ :=
  (-c.s^3/8) * c.w020 + (c.s^3/8) * c.w021 + (-Complex.I*c.s^3/8) * c.w030 + (Complex.I*c.s^3/8) * c.w031 + (c.s^3/8) * c.w120 + (-c.s^3/8) * c.w121 + (Complex.I*c.s^3/8) * c.w130 + (-Complex.I*c.s^3/8) * c.w131

/-- NP lambda = -mbar^a mbar^b nabla_b n_a on branch 1. -/
def lamNP1 (c : Conn) : ℂ :=
  (-c.s^3/8) * c.w022 + (-Complex.I*c.s^3/8) * c.w023 + (-Complex.I*c.s^3/8) * c.w032 + (-Complex.I^2*c.s^3/8) * c.w033 + (c.s^3/8) * c.w122 + (Complex.I*c.s^3/8) * c.w123 + (Complex.I*c.s^3/8) * c.w132 + (Complex.I^2*c.s^3/8) * c.w133

/-- branch covector component b_a = lambda n_a - sigma l_a - nu mbar_a + kappa m_a, branch 1, a = 0 (SM eq:sf-bth). -/
def bC1_0 (c : Conn) : ℂ :=
  (c.s/2) * (lamNP1 c) + (-c.s/2) * (sig1 c)

/-- branch covector component b_a = lambda n_a - sigma l_a - nu mbar_a + kappa m_a, branch 1, a = 1 (SM eq:sf-bth). -/
def bC1_1 (c : Conn) : ℂ :=
  (c.s/2) * (lamNP1 c) + (c.s/2) * (sig1 c)

/-- branch covector component b_a = lambda n_a - sigma l_a - nu mbar_a + kappa m_a, branch 1, a = 2 (SM eq:sf-bth). -/
def bC1_2 (c : Conn) : ℂ :=
  (c.s/2) * (nu1 c) + (-c.s/2) * (kap1 c)

/-- branch covector component b_a = lambda n_a - sigma l_a - nu mbar_a + kappa m_a, branch 1, a = 3 (SM eq:sf-bth). -/
def bC1_3 (c : Conn) : ℂ :=
  (Complex.I*c.s/2) * (nu1 c) + (Complex.I*c.s/2) * (kap1 c)

/-- NP spin coefficient kappa = m^a l^b nabla_b l_a on the branch-2 tetrad (CONV l.13). -/
def kap2 (c : Conn) : ℂ :=
  (-Complex.I*c.s^3/8) * c.w010 + (-Complex.I*c.s^3/8) * c.w012 + (c.s^3/8) * c.w030 + (c.s^3/8) * c.w032 + (Complex.I*c.s^3/8) * c.w120 + (Complex.I*c.s^3/8) * c.w122 + (c.s^3/8) * c.w230 + (c.s^3/8) * c.w232

/-- NP sigma = m^a m^b nabla_b l_a on branch 2. -/
def sig2 (c : Conn) : ℂ :=
  (Complex.I^2*c.s^3/8) * c.w011 + (-Complex.I*c.s^3/8) * c.w013 + (-Complex.I*c.s^3/8) * c.w031 + (c.s^3/8) * c.w033 + (-Complex.I^2*c.s^3/8) * c.w121 + (Complex.I*c.s^3/8) * c.w123 + (-Complex.I*c.s^3/8) * c.w231 + (c.s^3/8) * c.w233

/-- NP nu = -mbar^a n^b nabla_b n_a on branch 2. -/
def nu2 (c : Conn) : ℂ :=
  (-Complex.I*c.s^3/8) * c.w010 + (Complex.I*c.s^3/8) * c.w012 + (-c.s^3/8) * c.w030 + (c.s^3/8) * c.w032 + (-Complex.I*c.s^3/8) * c.w120 + (Complex.I*c.s^3/8) * c.w122 + (c.s^3/8) * c.w230 + (-c.s^3/8) * c.w232

/-- NP lambda = -mbar^a mbar^b nabla_b n_a on branch 2. -/
def lamNP2 (c : Conn) : ℂ :=
  (-Complex.I^2*c.s^3/8) * c.w011 + (-Complex.I*c.s^3/8) * c.w013 + (-Complex.I*c.s^3/8) * c.w031 + (-c.s^3/8) * c.w033 + (-Complex.I^2*c.s^3/8) * c.w121 + (-Complex.I*c.s^3/8) * c.w123 + (Complex.I*c.s^3/8) * c.w231 + (c.s^3/8) * c.w233

/-- branch covector component b_a = lambda n_a - sigma l_a - nu mbar_a + kappa m_a, branch 2, a = 0 (SM eq:sf-bth). -/
def bC2_0 (c : Conn) : ℂ :=
  (c.s/2) * (lamNP2 c) + (-c.s/2) * (sig2 c)

/-- branch covector component b_a = lambda n_a - sigma l_a - nu mbar_a + kappa m_a, branch 2, a = 1 (SM eq:sf-bth). -/
def bC2_1 (c : Conn) : ℂ :=
  (Complex.I*c.s/2) * (nu2 c) + (Complex.I*c.s/2) * (kap2 c)

/-- branch covector component b_a = lambda n_a - sigma l_a - nu mbar_a + kappa m_a, branch 2, a = 2 (SM eq:sf-bth). -/
def bC2_2 (c : Conn) : ℂ :=
  (c.s/2) * (lamNP2 c) + (c.s/2) * (sig2 c)

/-- branch covector component b_a = lambda n_a - sigma l_a - nu mbar_a + kappa m_a, branch 2, a = 3 (SM eq:sf-bth). -/
def bC2_3 (c : Conn) : ℂ :=
  (c.s/2) * (nu2 c) + (-c.s/2) * (kap2 c)

/-- NP spin coefficient kappa = m^a l^b nabla_b l_a on the branch-3 tetrad (CONV l.13). -/
def kap3 (c : Conn) : ℂ :=
  (c.s^3/8) * c.w010 + (c.s^3/8) * c.w013 + (-Complex.I*c.s^3/8) * c.w020 + (-Complex.I*c.s^3/8) * c.w023 + (-c.s^3/8) * c.w130 + (-c.s^3/8) * c.w133 + (Complex.I*c.s^3/8) * c.w230 + (Complex.I*c.s^3/8) * c.w233

/-- NP sigma = m^a m^b nabla_b l_a on branch 3. -/
def sig3 (c : Conn) : ℂ :=
  (c.s^3/8) * c.w011 + (-Complex.I*c.s^3/8) * c.w012 + (-Complex.I*c.s^3/8) * c.w021 + (Complex.I^2*c.s^3/8) * c.w022 + (-c.s^3/8) * c.w131 + (Complex.I*c.s^3/8) * c.w132 + (Complex.I*c.s^3/8) * c.w231 + (-Complex.I^2*c.s^3/8) * c.w232

/-- NP nu = -mbar^a n^b nabla_b n_a on branch 3. -/
def nu3 (c : Conn) : ℂ :=
  (-c.s^3/8) * c.w010 + (c.s^3/8) * c.w013 + (-Complex.I*c.s^3/8) * c.w020 + (Complex.I*c.s^3/8) * c.w023 + (-c.s^3/8) * c.w130 + (c.s^3/8) * c.w133 + (-Complex.I*c.s^3/8) * c.w230 + (Complex.I*c.s^3/8) * c.w233

/-- NP lambda = -mbar^a mbar^b nabla_b n_a on branch 3. -/
def lamNP3 (c : Conn) : ℂ :=
  (-c.s^3/8) * c.w011 + (-Complex.I*c.s^3/8) * c.w012 + (-Complex.I*c.s^3/8) * c.w021 + (-Complex.I^2*c.s^3/8) * c.w022 + (-c.s^3/8) * c.w131 + (-Complex.I*c.s^3/8) * c.w132 + (-Complex.I*c.s^3/8) * c.w231 + (-Complex.I^2*c.s^3/8) * c.w232

/-- branch covector component b_a = lambda n_a - sigma l_a - nu mbar_a + kappa m_a, branch 3, a = 0 (SM eq:sf-bth). -/
def bC3_0 (c : Conn) : ℂ :=
  (c.s/2) * (lamNP3 c) + (-c.s/2) * (sig3 c)

/-- branch covector component b_a = lambda n_a - sigma l_a - nu mbar_a + kappa m_a, branch 3, a = 1 (SM eq:sf-bth). -/
def bC3_1 (c : Conn) : ℂ :=
  (c.s/2) * (nu3 c) + (-c.s/2) * (kap3 c)

/-- branch covector component b_a = lambda n_a - sigma l_a - nu mbar_a + kappa m_a, branch 3, a = 2 (SM eq:sf-bth). -/
def bC3_2 (c : Conn) : ℂ :=
  (Complex.I*c.s/2) * (nu3 c) + (Complex.I*c.s/2) * (kap3 c)

/-- branch covector component b_a = lambda n_a - sigma l_a - nu mbar_a + kappa m_a, branch 3, a = 3 (SM eq:sf-bth). -/
def bC3_3 (c : Conn) : ℂ :=
  (c.s/2) * (lamNP3 c) + (c.s/2) * (sig3 c)

/-- FS self-dual 2-form U_1, component (0,1), U_1 = (1/sqrt2)(theta^0^theta^1 - i *_FS(theta^0^theta^1)). -/
def U1_01 (c : Conn) : ℂ :=
  -c.s/2

/-- FS self-dual 2-form U_1, component (2,3), U_1 = (1/sqrt2)(theta^0^theta^1 - i *_FS(theta^0^theta^1)). -/
def U1_23 (c : Conn) : ℂ :=
  Complex.I*c.s/2

/-- delta U_1 component c = 0: -g_FS^(de) (nabla_d U_i)_(e c). -/
def dU1_0 (c : Conn) : ℂ :=
  (U1_01 c) * (-c.w122 - c.w133) + (U1_23 c) * (c.w023 - c.w032)

/-- delta U_1 component c = 1: -g_FS^(de) (nabla_d U_i)_(e c). -/
def dU1_1 (c : Conn) : ℂ :=
  (U1_01 c) * (-c.w022 - c.w033) + (U1_23 c) * (c.w123 - c.w132)

/-- delta U_1 component c = 2: -g_FS^(de) (nabla_d U_i)_(e c). -/
def dU1_2 (c : Conn) : ℂ :=
  (U1_01 c) * (c.w021 - c.w120) + (U1_23 c) * (-c.w030 + c.w131)

/-- delta U_1 component c = 3: -g_FS^(de) (nabla_d U_i)_(e c). -/
def dU1_3 (c : Conn) : ℂ :=
  (U1_01 c) * (c.w031 - c.w130) + (U1_23 c) * (c.w020 - c.w121)

/-- FS invariant one-form lambda_1 = U_1(delta U_1), component 0: U_ab g_FS^(bc) (delta U)_c. -/
def lamFS1_0 (c : Conn) : ℂ :=
  (U1_01 c) * (dU1_1 c)

/-- FS invariant one-form lambda_1 = U_1(delta U_1), component 1: U_ab g_FS^(bc) (delta U)_c. -/
def lamFS1_1 (c : Conn) : ℂ :=
  (U1_01 c) * (dU1_0 c)

/-- FS invariant one-form lambda_1 = U_1(delta U_1), component 2: U_ab g_FS^(bc) (delta U)_c. -/
def lamFS1_2 (c : Conn) : ℂ :=
  (U1_23 c) * (dU1_3 c)

/-- FS invariant one-form lambda_1 = U_1(delta U_1), component 3: U_ab g_FS^(bc) (delta U)_c. -/
def lamFS1_3 (c : Conn) : ℂ :=
  -(U1_23 c) * (dU1_2 c)

/-- FS self-dual 2-form U_2, component (0,2), U_2 = (1/sqrt2)(theta^0^theta^2 - i *_FS(theta^0^theta^2)). -/
def U2_02 (c : Conn) : ℂ :=
  -c.s/2

/-- FS self-dual 2-form U_2, component (1,3), U_2 = (1/sqrt2)(theta^0^theta^2 - i *_FS(theta^0^theta^2)). -/
def U2_13 (c : Conn) : ℂ :=
  -Complex.I*c.s/2

/-- delta U_2 component c = 0: -g_FS^(de) (nabla_d U_i)_(e c). -/
def dU2_0 (c : Conn) : ℂ :=
  (U2_02 c) * (c.w121 - c.w233) + (U2_13 c) * (c.w013 - c.w031)

/-- delta U_2 component c = 1: -g_FS^(de) (nabla_d U_i)_(e c). -/
def dU2_1 (c : Conn) : ℂ :=
  (U2_02 c) * (c.w012 + c.w120) + (U2_13 c) * (-c.w030 + c.w232)

/-- delta U_2 component c = 2: -g_FS^(de) (nabla_d U_i)_(e c). -/
def dU2_2 (c : Conn) : ℂ :=
  (U2_02 c) * (-c.w011 - c.w033) + (U2_13 c) * (-c.w123 - c.w231)

/-- delta U_2 component c = 3: -g_FS^(de) (nabla_d U_i)_(e c). -/
def dU2_3 (c : Conn) : ℂ :=
  (U2_02 c) * (c.w032 - c.w230) + (U2_13 c) * (c.w010 + c.w122)

/-- FS invariant one-form lambda_2 = U_2(delta U_2), component 0: U_ab g_FS^(bc) (delta U)_c. -/
def lamFS2_0 (c : Conn) : ℂ :=
  (U2_02 c) * (dU2_2 c)

/-- FS invariant one-form lambda_2 = U_2(delta U_2), component 1: U_ab g_FS^(bc) (delta U)_c. -/
def lamFS2_1 (c : Conn) : ℂ :=
  (U2_13 c) * (dU2_3 c)

/-- FS invariant one-form lambda_2 = U_2(delta U_2), component 2: U_ab g_FS^(bc) (delta U)_c. -/
def lamFS2_2 (c : Conn) : ℂ :=
  (U2_02 c) * (dU2_0 c)

/-- FS invariant one-form lambda_2 = U_2(delta U_2), component 3: U_ab g_FS^(bc) (delta U)_c. -/
def lamFS2_3 (c : Conn) : ℂ :=
  -(U2_13 c) * (dU2_1 c)

/-- FS self-dual 2-form U_3, component (0,3), U_3 = (1/sqrt2)(theta^0^theta^3 - i *_FS(theta^0^theta^3)). -/
def U3_03 (c : Conn) : ℂ :=
  -c.s/2

/-- FS self-dual 2-form U_3, component (1,2), U_3 = (1/sqrt2)(theta^0^theta^3 - i *_FS(theta^0^theta^3)). -/
def U3_12 (c : Conn) : ℂ :=
  Complex.I*c.s/2

/-- delta U_3 component c = 0: -g_FS^(de) (nabla_d U_i)_(e c). -/
def dU3_0 (c : Conn) : ℂ :=
  (U3_03 c) * (c.w131 + c.w232) + (U3_12 c) * (c.w012 - c.w021)

/-- delta U_3 component c = 1: -g_FS^(de) (nabla_d U_i)_(e c). -/
def dU3_1 (c : Conn) : ℂ :=
  (U3_03 c) * (c.w013 + c.w130) + (U3_12 c) * (-c.w020 - c.w233)

/-- delta U_3 component c = 2: -g_FS^(de) (nabla_d U_i)_(e c). -/
def dU3_2 (c : Conn) : ℂ :=
  (U3_03 c) * (c.w023 + c.w230) + (U3_12 c) * (c.w010 + c.w133)

/-- delta U_3 component c = 3: -g_FS^(de) (nabla_d U_i)_(e c). -/
def dU3_3 (c : Conn) : ℂ :=
  (U3_03 c) * (-c.w011 - c.w022) + (U3_12 c) * (-c.w132 + c.w231)

/-- FS invariant one-form lambda_3 = U_3(delta U_3), component 0: U_ab g_FS^(bc) (delta U)_c. -/
def lamFS3_0 (c : Conn) : ℂ :=
  (U3_03 c) * (dU3_3 c)

/-- FS invariant one-form lambda_3 = U_3(delta U_3), component 1: U_ab g_FS^(bc) (delta U)_c. -/
def lamFS3_1 (c : Conn) : ℂ :=
  (U3_12 c) * (dU3_2 c)

/-- FS invariant one-form lambda_3 = U_3(delta U_3), component 2: U_ab g_FS^(bc) (delta U)_c. -/
def lamFS3_2 (c : Conn) : ℂ :=
  -(U3_12 c) * (dU3_1 c)

/-- FS invariant one-form lambda_3 = U_3(delta U_3), component 3: U_ab g_FS^(bc) (delta U)_c. -/
def lamFS3_3 (c : Conn) : ℂ :=
  (U3_03 c) * (dU3_0 c)

/-- H2 on branch 1: b_1 = -(lambda^FS_2 - lambda^FS_3), the four components a = 0..3 (c = -1 in fs1). -/
def H2stmt1 (c : Conn) : Prop :=
  bC1_0 c = -(lamFS2_0 c - lamFS3_0 c) ∧
  bC1_1 c = -(lamFS2_1 c - lamFS3_1 c) ∧
  bC1_2 c = -(lamFS2_2 c - lamFS3_2 c) ∧
  bC1_3 c = -(lamFS2_3 c - lamFS3_3 c)

/-- H2 on branch 2: b_2 = -(lambda^FS_3 - lambda^FS_1), the four components a = 0..3 (c = -1 in fs1). -/
def H2stmt2 (c : Conn) : Prop :=
  bC2_0 c = -(lamFS3_0 c - lamFS1_0 c) ∧
  bC2_1 c = -(lamFS3_1 c - lamFS1_1 c) ∧
  bC2_2 c = -(lamFS3_2 c - lamFS1_2 c) ∧
  bC2_3 c = -(lamFS3_3 c - lamFS1_3 c)

/-- H2 on branch 3: b_3 = -(lambda^FS_1 - lambda^FS_2), the four components a = 0..3 (c = -1 in fs1). -/
def H2stmt3 (c : Conn) : Prop :=
  bC3_0 c = -(lamFS1_0 c - lamFS2_0 c) ∧
  bC3_1 c = -(lamFS1_1 c - lamFS2_1 c) ∧
  bC3_2 c = -(lamFS1_2 c - lamFS2_2 c) ∧
  bC3_3 c = -(lamFS1_3 c - lamFS2_3 c)

end GSWeyl.LT22

end
