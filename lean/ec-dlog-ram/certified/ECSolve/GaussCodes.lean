import ECSolve.GaussTrack
import InverseRoot
import FactorProduct

/-!
# Rational pairs and dyadic Gaussian integers

A pair of reduced fractions is cleared with the product of the
denominators. All conversions, including the two distinct rounding
rules, then use Gaussian integers. The implementation of inverse roots
uses the three integer square roots in the analytic development.
-/

namespace ECSolve.Gauss
open BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson
open BinaryEC.Moment (GaussianQ)

namespace Cq

theorem embed_inj : Function.Injective Moment.embed := Subtype.val_injective

theorem prod_embed (z w : Cq) : embedPair (prod z w) = embedPair z * embedPair w := by
  apply embed_inj
  rw [map_mul,embed,embed,embed,prod_val]

theorem int_embed (n : ℤ) : embedPair ((n:ℚ),0) = (n:GaussianQ) := by
  apply embed_inj
  simp [embed,value]

theorem one_embed : embedPair (1,0) = (1:GaussianQ) := by
  apply embed_inj
  rw [embed,one,map_one]

def power (x : Cq) : ℕ → Cq
  | 0 => (1,0)
  | k+1 => prod (power x k) x

theorem power_embed (x : Cq) (k : ℕ) : embedPair (power x k) = (embedPair x)^k := by
  induction k with
  | zero => rw [power,one_embed,pow_zero]
  | succ k ih => rw [power,prod_embed,ih,pow_succ]

def den (x : Cq) : ℕ := x.1.den * x.2.den

def num (x : Cq) : GaussianInt :=
  ⟨x.1.num*x.2.den,x.2.num*x.1.den⟩

theorem den_pos (x : Cq) : 0 < den x := Nat.mul_pos x.1.den_pos x.2.den_pos

theorem cleared (x : Cq) : (den x:ℂ)*value x = GaussianInt.toComplex (num x) := by
  rw [GaussianInt.toComplex_def',value,den,num]
  dsimp only
  push_cast
  have he (a : ℚ) : (a.num:ℂ) = (a:ℂ)*a.den := by
    have hp : (a.den:ℂ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    exact (div_eq_iff hp).mp (Rat.cast_def a).symm
  rw [he,he]
  ring

def factor (P : ℕ) (x : Cq) : GaussianInt := factorCodeInt P (den x) (num x)

theorem factor_eq (P : ℕ) (x : Cq) : factor P x = factorCode P (embedPair x) := by
  symm
  exact factorCode_eq_int P (den_pos x) (by rw [embed];exact cleared x)

def term (f : GaussianInt) (x : Cq) : GaussianInt := productCodeInt (den x) f (num x)

theorem term_eq (P : ℕ) (f : GaussianInt) (x : Cq) :
    term f x = encode P (decode (P+1) f * value x) :=
  (encode_product_eq_int P f (den_pos x) (cleared x)).symm

def rootInv (q : ℕ) (z : Cq) : Cq :=
  let a := inverseRootNumerators q z.1 z.2
  ((a.1:ℚ)/2^(q+2),(a.2:ℚ)/2^(q+2))

theorem rootInv_embed (q : ℕ) (z : Cq) :
    embedPair (rootInv q z) = inverseRoot q z.1 z.2 := by
  apply embed_inj
  rw [embed]
  rfl

def roots (q : ℕ) : List Cq → Cq
  | [] => (1,0)
  | z :: rest => prod (roots q rest) (rootInv q z)

theorem root_bound {q J H : ℕ} (z : Cq) (hb : z.2.den ≤ 2^H) (hp : 0 < z.2)
    (hJ : inverseRootBits q H ≤ J) :
    ProductBound H J q 1 (root (value z))⁻¹ (embedPair (rootInv q z)) := by
  rw [rootInv_embed]
  exact ProductBound.single (inverseRoot_norm z.1 z.2 hb hp)
    ((inverseRoot_bits_of_den q hb hp).mono hJ) (inverseRoot_error _ _ _ hp)

theorem roots_bound {q J H : ℕ} {zs : List Cq} (hp : ∀ z ∈ zs, PoleBits H z)
    (hJ : inverseRootBits q H ≤ J) :
    ProductBound H J q zs.length (scalar zs) (embedPair (roots q zs)) := by
  induction zs with
  | nil =>
    rw [roots,one_embed,scalar]
    exact ProductBound.one _ _ _
  | cons z tail ih =>
    rw [roots,prod_embed,scalar,div_eq_mul_inv]
    have hz := hp z List.mem_cons_self
    exact (ih fun w hw => hp w (List.mem_cons_of_mem _ hw)).mul
      (root_bound z hz.2.2.2 hz.1 hJ)

end Cq

theorem PoleBits.mono {z : Cq} {H J : ℕ} (hz : PoleBits H z) (h : H ≤ J) : PoleBits J z :=
  ⟨hz.1,hz.2.1.mono h,hz.2.2.mono h⟩

end ECSolve.Gauss
