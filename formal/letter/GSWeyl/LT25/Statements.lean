import Mathlib

/-!
# LT25: the dictionary S~ = G(zeta) b + d phi(zeta) from the Bianchi relation and the defining system (statements)

Lane gsw-lt25-lean-dictionary-identity-from-bianchi-and-defining-system-20261021.  Certificate of FS1's result H3
(`near-typeD/phase15/fs1/FS1-DICTIONARY.md` Sec. 3, `fs1/fs1_symbolic.py` Part B).

Field: an arbitrary field `K` with `CharZero K` (stronger than the complex numbers).

Symbols (`Sym K`, ONE component of each covector, in any basis; every equation below is linear in the covectors with scalar
coefficients, so the statement for one component, for arbitrary values, is the statement for all components; fs1's formal
`lambda_k = e_k` is the special case `l_k = e_k`):
* `mu1, mu2` : eigenvalues of C*, `mu3 = -mu1 - mu2` (trace-free), `alpha_i = -mu_i / 4`;
* `l1, l2, l3` : the Ferrando-Saez one-forms lambda_k;  `dm1, dm2, dm3` : the differentials d mu_k (formal symbols);
* `b1, b2, b3` : the branch covectors b_i;  `S, T` : the covectors S and T solving the defining system.

Hypotheses (each a `Prop`-valued definition, one per equation):
* `hypb_i` : b_i = -(lambda_j - lambda_k)   ((i,j,k) cyclic; FS1 H2 with c = -1);
* `hypB_i` : (d mu_i)/mu_i = -zeta_i b_i - 3 lambda_i,  i.e. d ln alpha_i = -zeta_i b_i - 3 lambda_i (vacuum Bianchi relation of
  Ferrando-Saez, per branch), zeta_i = (mu_j - mu_k)/mu_i;
* `hypE_k` : Y_k + mu_k S + d_k T = 0, the defining system of S_N in the eigenframe form of fs1 (Yk, d_k, ddk transcribed from
  `fs1_symbolic.py` Part B; d_k = 16 I - (3/2) mu_k^2, Y_k = -ddk + (d_i + d_j - 2 d_k) lambda_k + (d_i - d_j)(lambda_i - lambda_j) with
  {i, j} = {1,2,3} minus {k} in increasing order, ddk = ds/2 - 3 mu_k dmu_k, ds = 2 sum mu_k dmu_k);
* non-vanishing: `nvI` (I != 0), `nvJ` (J != 0), `nvD` (Delta != 0), `nvz_i` (zeta_i (zeta_i^2 - 1)(zeta_i^2 - 9)(zeta_i^2 + 3) != 0);
  I = (mu1^2 + mu2^2 + mu3^2)/32, J = mu1 mu2 mu3/128, Delta = I^3 - 27 J^2.

Conclusion `concl_i` : S~ - G(zeta_i) b_i - phi'(zeta_i) dz_i = 0 with S~ = -I S/(18 J), G = (3 + z^2)/z,
phi' = -2z/(z^2 - 9) + (2/3) z/(z^2 - 1) and dz_i = ((dm_j - dm_k) mu_i - (mu_j - mu_k) dm_i)/mu_i^2 (quotient rule).
`d phi` is the formal differential phi'(zeta) d zeta; no logarithm enters Lean.
-/

namespace GSWeyl.LT25

/-- one component of each covector symbol of the identity -/
structure Sym (K : Type*) where
  mu1 : K
  mu2 : K
  l1 : K
  l2 : K
  l3 : K
  dm1 : K
  dm2 : K
  dm3 : K
  b1 : K
  b2 : K
  b3 : K
  S : K
  T : K

variable {K : Type*} [Field K]

def mu3 (c : Sym K) : K := -c.mu1 - c.mu2
def ssum (c : Sym K) : K := c.mu1 ^ 2 + c.mu2 ^ 2 + mu3 c ^ 2
def Iv (c : Sym K) : K := ssum c / 32
def Jv (c : Sym K) : K := c.mu1 * c.mu2 * mu3 c / 128
def Dlt (c : Sym K) : K := Iv c ^ 3 - 27 * Jv c ^ 2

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

def zeta1 (c : Sym K) : K := (c.mu2 - mu3 c) / c.mu1
def zeta2 (c : Sym K) : K := (mu3 c - c.mu1) / c.mu2
def zeta3 (c : Sym K) : K := (c.mu1 - c.mu2) / mu3 c
def dz1 (c : Sym K) : K := ((c.dm2 - c.dm3) * c.mu1 - (c.mu2 - mu3 c) * c.dm1) / c.mu1 ^ 2
def dz2 (c : Sym K) : K := ((c.dm3 - c.dm1) * c.mu2 - (mu3 c - c.mu1) * c.dm2) / c.mu2 ^ 2
def dz3 (c : Sym K) : K := ((c.dm1 - c.dm2) * mu3 c - (c.mu1 - c.mu2) * c.dm3) / mu3 c ^ 2
def Gf (z : K) : K := (3 + z ^ 2) / z
def phip (z : K) : K := -2 * z / (z ^ 2 - 9) + (2 / 3) * z / (z ^ 2 - 1)

/-- H2 (c = -1): b_i = -(lambda_j - lambda_k) -/
def hypb1 (c : Sym K) : Prop := c.b1 = -(c.l2 - c.l3)
def hypb2 (c : Sym K) : Prop := c.b2 = -(c.l3 - c.l1)
def hypb3 (c : Sym K) : Prop := c.b3 = -(c.l1 - c.l2)
/-- vacuum Bianchi relation per branch: d ln alpha_i = -zeta_i b_i - 3 lambda_i -/
def hypB1 (c : Sym K) : Prop := c.dm1 / c.mu1 = -zeta1 c * c.b1 - 3 * c.l1
def hypB2 (c : Sym K) : Prop := c.dm2 / c.mu2 = -zeta2 c * c.b2 - 3 * c.l2
def hypB3 (c : Sym K) : Prop := c.dm3 / mu3 c = -zeta3 c * c.b3 - 3 * c.l3
/-- the defining system of S_N in the eigenframe form of fs1 -/
def hypE1 (c : Sym K) : Prop := Y1 c + c.mu1 * c.S + d1 c * c.T = 0
def hypE2 (c : Sym K) : Prop := Y2 c + c.mu2 * c.S + d2 c * c.T = 0
def hypE3 (c : Sym K) : Prop := Y3 c + mu3 c * c.S + d3 c * c.T = 0
/-- non-vanishing hypotheses -/
def nvI (c : Sym K) : Prop := Iv c ≠ 0
def nvJ (c : Sym K) : Prop := Jv c ≠ 0
def nvD (c : Sym K) : Prop := Dlt c ≠ 0
def nvz1 (c : Sym K) : Prop := zeta1 c * (zeta1 c ^ 2 - 1) * (zeta1 c ^ 2 - 9) * (zeta1 c ^ 2 + 3) ≠ 0
def nvz2 (c : Sym K) : Prop := zeta2 c * (zeta2 c ^ 2 - 1) * (zeta2 c ^ 2 - 9) * (zeta2 c ^ 2 + 3) ≠ 0
def nvz3 (c : Sym K) : Prop := zeta3 c * (zeta3 c ^ 2 - 1) * (zeta3 c ^ 2 - 9) * (zeta3 c ^ 2 + 3) ≠ 0
/-- conclusion on branch i: S~ - G(zeta_i) b_i - phi'(zeta_i) dz_i = 0, S~ = -I S / (18 J) -/
def concl1 (c : Sym K) : Prop :=
  -Iv c * c.S / (18 * Jv c) - (Gf (zeta1 c) * c.b1 + phip (zeta1 c) * dz1 c) = 0
def concl2 (c : Sym K) : Prop :=
  -Iv c * c.S / (18 * Jv c) - (Gf (zeta2 c) * c.b2 + phip (zeta2 c) * dz2 c) = 0
def concl3 (c : Sym K) : Prop :=
  -Iv c * c.S / (18 * Jv c) - (Gf (zeta3 c) * c.b3 + phip (zeta3 c) * dz3 c) = 0

end GSWeyl.LT25
