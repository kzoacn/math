import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.Ring

/-!
# From sigma factors to multiplicative theta factors

The analytic comparison of one sigma factor with one theta factor is an
input. Here we check all powers in the quotient in arbitrary finite rank.
Only the single and pair denominator factors must be units. In particular
the theta value at the argument indexed by v is allowed to vanish.
-/

namespace ECIdentity.Scales

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {K : Type*} [CommRing K] {G : Type*} [CommGroup G]

/-- Single-point exponent in the sigma denominator. -/
def A (v : ι → ℤ) (i : ι) : ℤ := 2 * v i ^ 2 - v i * ∑ j, v j

/-- Embed the strictly upper triangular pair exponents into the full square. -/
def B (v : ι → ℤ) (i j : ι) : ℤ := if i < j then v i * v j else 0

def D (v : ι → ℤ) : ℤ := (∑ i, A v i) + ∑ i, ∑ j, B v i j

def dilate (b : ℤ) (v : ι → ℤ) : ι → ℤ := fun i => b * v i

def chooseTwo (a : ℤ) : ℤ := a * (a - 1) / 2

theorem twice_chooseTwo (a : ℤ) : 2 * chooseTwo a = a ^ 2 - a := by
  unfold chooseTwo
  obtain ⟨k, h⟩ : ∃ k : ℤ, a = 2*k ∨ a = 2*k+1 := ⟨a/2, by omega⟩
  rcases h with h | h
  · rw [h, show 2*k * (2*k-1) = 2*(k*(2*k-1)) by ring,
      Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0)]
    ring
  · rw [h, show (2*k+1) * (2*k+1-1) = 2*(k*(2*k+1)) by ring,
      Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0)]
    ring

@[to_additive]
lemma split_prod {M : Type*} [CommMonoid M] (f : ι → ι → M) :
    (∏ i, ∏ j, if i < j then f i j * f j i else 1) * (∏ i, f i i) =
      ∏ i, ∏ j, f i j := by
  have hu (i j : ι) : (if i < j then f i j * f j i else 1) =
      (if i < j then f i j else 1) * (if i < j then f j i else 1) := by
    by_cases h : i < j <;> simp [h]
  have hl : (∏ i, ∏ j, if i < j then f j i else 1) =
      ∏ i, ∏ j, if j < i then f i j else 1 := prod_comm
  have hd (i : ι) : f i i = ∏ j, if i = j then f i j else 1 :=
    (Fintype.prod_ite_eq i (f i)).symm
  simp_rw [hu, prod_mul_distrib]
  rw [hl, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [hd, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, not_lt_of_ge h.le, h.ne]
  · simp [h]
  · simp [h, not_lt_of_ge h.le, h.ne']

/-- The quadratic exponential cancels, even over rings of characteristic two. -/
theorem quadratic (v : ι → ℤ) (z : ι → K) :
    (∑ i, (v i : K) * z i)^2 =
      (∑ i, (A v i : K) * z i ^ 2) + ∑ i, ∑ j, (B v i j : K) * (z i + z j)^2 := by
  let f (i j : ι) := (v i : K) * v j * z i * (z i + z j)
  have hp (i j : ι) : (B v i j : K) * (z i + z j)^2 =
      if i < j then f i j + f j i else 0 := by
    by_cases h : i < j <;> simp [B, h, f]
    ring
  have hd (i : ι) : (A v i : K) * z i ^ 2 =
      f i i - ∑ j, (v i : K) * v j * z i ^ 2 := by
    simp only [A, f, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_pow,
      Int.cast_sum, ← sum_mul, ← mul_sum]
    ring
  simp_rw [hp, hd]
  rw [sum_sub_distrib, sub_add_eq_add_sub, add_comm, split_sum, sq, sum_mul,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  ring

omit [LinearOrder ι] in
lemma A_dilate (b : ℤ) (v : ι → ℤ) (i : ι) :
    A (dilate b v) i = A v i * b^2 := by
  simp only [A, dilate, ← mul_sum]
  ring

omit [Fintype ι] in
lemma B_dilate (b : ℤ) (v : ι → ℤ) (i j : ι) :
    B (dilate b v) i j = B v i j * b^2 := by
  by_cases h : i < j <;> simp [B, dilate, h]
  ring

theorem D_dilate (b : ℤ) (v : ι → ℤ) : D (dilate b v) = D v * b^2 := by
  simp only [D, A_dilate, B_dilate, ← sum_mul, add_mul]

/-- The coefficient on each single variable after the pair terms are expanded. -/
theorem linear (v : ι → ℤ) (i : ι) :
    A v i + (∑ j, B v i j) + (∑ j, B v j i) = v i ^ 2 := by
  have h (j : ι) : B v i j + B v j i = v i * v j - (if i = j then v i * v j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [B, h, not_lt_of_ge h.le, h.ne]
    · simp [B, h]
    · simp [B, h, not_lt_of_ge h.le, h.ne', mul_comm]
  rw [add_assoc, ← sum_add_distrib]
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, Fintype.sum_ite_eq i (fun j => v i * v j), A]
  ring

/-- The denominator product, with integer powers on units. -/
def mixed (v : ι → ℤ) (x : ι → G) (y : ι → ι → G) : G :=
  (∏ i, x i ^ A v i) * ∏ i, ∏ j, y i j ^ B v i j

omit [LinearOrder ι] in
lemma pow_sum (a : G) (f : ι → ℤ) : (∏ i, a ^ f i) = a ^ ∑ i, f i := by
  classical
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add]

lemma mixed_mul (v : ι → ℤ) (x x' : ι → G) (y y' : ι → ι → G) :
    mixed v (fun i => x i * x' i) (fun i j => y i j * y' i j) =
      mixed v x y * mixed v x' y' := by
  simp only [mixed, mul_zpow, prod_mul_distrib]
  exact mul_mul_mul_comm _ _ _ _

lemma mixed_inv (v : ι → ℤ) (x : ι → G) (y : ι → ι → G) :
    mixed v (fun i => (x i)⁻¹) (fun i j => (y i j)⁻¹) = (mixed v x y)⁻¹ := by
  simp only [mixed, inv_zpow, prod_inv_distrib, mul_inv]

lemma mixed_const (v : ι → ℤ) (a : G) :
    mixed v (fun _ => a) (fun _ _ => a) = a ^ D v := by
  simp only [mixed, pow_sum, D, zpow_add]

theorem mixed_dilate (b : ℤ) (v : ι → ℤ) (x : ι → G) (y : ι → ι → G) :
    mixed (dilate b v) x y = mixed v x y ^ (b^2 : ℤ) := by
  simp only [mixed, A_dilate, B_dilate, zpow_mul, prod_zpow, mul_zpow]

theorem mixed_linear (v : ι → ℤ) (r : ι → G) :
    mixed v r (fun i j => r i * r j) = ∏ i, r i ^ (v i ^ 2 : ℤ) := by
  have h : (∏ i, ∏ j, r j ^ B v i j) = ∏ i, ∏ j, r i ^ B v j i := prod_comm
  simp only [mixed, mul_zpow, prod_mul_distrib]
  rw [h, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [pow_sum, pow_sum, ← zpow_add, ← zpow_add, ← add_assoc, linear]

/-- Any exponential character of the additive parameter ring suffices. -/
theorem mixed_quadratic (v : ι → ℤ) (z : ι → K) (χ : K →+ Additive G) :
    mixed v (fun i => (χ (z i ^ 2)).toMul)
      (fun i j => (χ ((z i + z j)^2)).toMul) =
        (χ ((∑ i, (v i : K) * z i)^2)).toMul := by
  rw [quadratic, map_add]
  simp only [mixed, map_sum, ← zsmul_eq_mul, map_zsmul, toMul_add, toMul_sum, toMul_zsmul]

/-- Specializing the quadratic identity to the constant one vector. -/
theorem D_closed (v : ι → ℤ) :
    2 * D v = 3 * (∑ i, v i ^ 2) - (∑ i, v i)^2 := by
  have h := quadratic v (fun _ => (1:ℤ))
  simp only [Int.cast_id, mul_one, one_pow] at h
  rw [show ((1:ℤ)+1)^2 = 4 by decide] at h
  simp only [← sum_mul] at h
  have ha : (∑ i, A v i) = 2 * (∑ i, v i ^ 2) - (∑ i, v i)^2 := by
    simp only [A, sum_sub_distrib, ← mul_sum, ← sum_mul, sq]
  unfold D
  omega

def argument (v : ι → ℤ) (U : ι → G) : G := ∏ i, U i ^ v i

omit [LinearOrder ι] in
theorem argument_dilate (b : ℤ) (v : ι → ℤ) (U : ι → G) :
    argument (dilate b v) U = argument v U ^ b := by
  simp only [argument, dilate, zpow_mul', prod_zpow]

omit [LinearOrder ι] in
theorem argument_character (v : ι → ℤ) (z : ι → K) (ρ : K →+ Additive G) :
    (ρ (∑ i, (v i : K) * z i)).toMul = argument v (fun i => (ρ (z i)).toMul) := by
  simp only [argument, map_sum, ← zsmul_eq_mul, map_zsmul, toMul_sum, toMul_zsmul]

omit [LinearOrder ι] in
theorem argument_sq (v : ι → ℤ) (r : ι → G) :
    argument v r ^ 2 = argument v (fun i => r i ^ 2) := by
  simp only [argument, sq, prod_mul_distrib, mul_zpow]

omit [LinearOrder ι] in
theorem half_powers (v : ι → ℤ) (r : ι → G) :
    (∏ i, r i ^ (v i ^ 2 : ℤ)) * (argument v r)⁻¹ =
      ∏ i, (r i ^ 2) ^ chooseTwo (v i) := by
  rw [argument, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← zpow_sub, ← twice_chooseTwo, zpow_mul]
  rw [zpow_ofNat]

lemma mixed_congr (v : ι → ℤ) {x x' : ι → G} {y y' : ι → ι → G}
    (hx : ∀ i, x i = x' i) (hy : ∀ i j, i < j → y i j = y' i j) :
    mixed v x y = mixed v x' y' := by
  rw [mixed, mixed, funext hx]
  congr 1
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [hy i j h]
  · simp [B, h]

/-- g stands for γΛ, r for exp(-z/2), and e for exp(-cz²). -/
def sigmaUnit (g r e : G) : G := g⁻¹ * r⁻¹ * e

def thetaScale (v : ι → ℤ) (g : G) (U x : ι → G) (y : ι → ι → G) : G :=
  g ^ (D v - 1) * (∏ i, U i ^ chooseTwo (v i)) * (mixed v x y)⁻¹

private lemma cancel_factors (a b c d e f : G) :
    a⁻¹ * b⁻¹ * c * (d⁻¹ * e⁻¹ * c * f)⁻¹ = d * a⁻¹ * (e * b⁻¹) * f⁻¹ := by
  simp only [mul_inv, inv_inv]
  calc
    _ = c * c⁻¹ * (d * a⁻¹ * (e * b⁻¹) * f⁻¹) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel, one_mul]

/-- All denominator powers, including those of the exponential character. -/
theorem sigma_scale (v : ι → ℤ) (z : ι → K) (χ : K →+ Additive G)
    (g : G) (r x : ι → G) (y : ι → ι → G) :
    sigmaUnit g (argument v r) (χ ((∑ i, (v i : K) * z i)^2)).toMul *
      (mixed v
        (fun i => sigmaUnit g (r i) (χ (z i ^ 2)).toMul * x i)
        (fun i j => sigmaUnit g (r i * r j) (χ ((z i + z j)^2)).toMul * y i j))⁻¹ =
        thetaScale v g (fun i => r i ^ 2) x y := by
  unfold sigmaUnit
  rw [mixed_mul, mixed_mul, mixed_mul, mixed_const, mixed_inv, mixed_linear,
    mixed_quadratic, inv_zpow, cancel_factors, half_powers, thetaScale, zpow_sub, zpow_one]

variable {R : Type*} [CommRing R]

/-- The one-point comparison implies the sigma quotient formula. Both
exponentials are arbitrary characters. The values of sigma and theta
at the combined point are elements of R, with no regularity hypotheses. -/
theorem sigma_theta (v : ι → ℤ) (z : ι → K) (g : Rˣ) (ρ χ : K →+ Additive Rˣ)
    (σ : K → R) (Θ : Rˣ → R) (sx x : ι → Rˣ) (sy y : ι → ι → Rˣ)
    (hcmp : ∀ w, σ w = (sigmaUnit g (ρ w).toMul (χ (w^2)).toMul : Rˣ).val *
      Θ ((ρ w).toMul ^ 2))
    (hsx : ∀ i, (sx i : R) = σ (z i))
    (hsy : ∀ i j, i < j → (sy i j : R) = σ (z i + z j))
    (hx : ∀ i, (x i : R) = Θ ((ρ (z i)).toMul ^ 2))
    (hy : ∀ i j, i < j → (y i j : R) = Θ ((ρ (z i)).toMul ^ 2 * (ρ (z j)).toMul ^ 2)) :
    σ (∑ i, (v i : K) * z i) * (↑(mixed v sx sy)⁻¹ : R) =
      (thetaScale v g (fun i => (ρ (z i)).toMul ^ 2) x y : Rˣ).val *
        Θ (argument v (fun i => (ρ (z i)).toMul ^ 2)) := by
  have hd : mixed v sx sy = mixed v
      (fun i => sigmaUnit g (ρ (z i)).toMul (χ (z i ^ 2)).toMul * x i)
      (fun i j => sigmaUnit g ((ρ (z i)).toMul * (ρ (z j)).toMul)
        (χ ((z i + z j)^2)).toMul * y i j) := by
    apply mixed_congr
    · intro i
      apply Units.ext
      rw [hsx, hcmp, Units.val_mul, hx]
    · intro i j hij
      apply Units.ext
      rw [hsy i j hij, hcmp, map_add ρ, toMul_add, mul_pow, Units.val_mul, hy i j hij]
  rw [hcmp, argument_character, argument_sq, hd, mul_right_comm,
    ← Units.val_mul, sigma_scale]

/-- The unit multiplying the regular theta quotient. The exponent formula
for this factor is valid for all integer dilations. -/
def quotientScale (b : ℤ) (v : ι → ℤ) (g : G) (U x : ι → G) (y : ι → ι → G) : G :=
  g ^ ((b^2-1) * D v) *
    (∏ i, U i ^ (chooseTwo (b * v i) - chooseTwo (v i))) *
      mixed v x y ^ (1-b^2 : ℤ)

theorem quotient_eq (b : ℤ) (v : ι → ℤ) (g : G) (U x : ι → G) (y : ι → ι → G) :
    quotientScale b v g U x y =
      thetaScale (dilate b v) g U x y * (thetaScale v g U x y)⁻¹ := by
  rw [thetaScale, thetaScale, D_dilate, mixed_dilate, mul_inv, mul_inv, inv_inv,
    mul_mul_mul_comm, mul_mul_mul_comm (g ^ (D v * b^2 - 1)), ← zpow_sub,
    show D v * b^2 - 1 - (D v - 1) = (b^2 - 1) * D v by ring,
    ← prod_inv_distrib, ← prod_mul_distrib]
  simp only [quotientScale, dilate, zpow_sub, zpow_one, mul_comm]

theorem quotient_mul (b : ℤ) (v : ι → ℤ) (g : G) (U x : ι → G) (y : ι → ι → G) :
    quotientScale b v g U x y * thetaScale v g U x y =
      thetaScale (dilate b v) g U x y := by
  rw [quotient_eq, inv_mul_cancel_right]

theorem quotient_comp (a b : ℤ) (v : ι → ℤ) (g : G) (U x : ι → G) (y : ι → ι → G) :
    quotientScale a (dilate b v) g U x y * quotientScale b v g U x y =
      quotientScale (a*b) v g U x y := by
  have h : dilate a (dilate b v) = dilate (a*b) v := by
    funext i
    exact (mul_assoc _ _ _).symm
  rw [quotient_eq, quotient_eq, quotient_eq, h, mul_assoc, inv_mul_cancel_left]

theorem quotient_zero (b : ℤ) (g : G) (U x : ι → G) (y : ι → ι → G) :
    quotientScale b (fun _ => 0) g U x y = 1 := by
  rw [quotient_eq, show dilate b (fun _ : ι => 0) = (fun _ => 0) by
    funext i
    exact mul_zero b, mul_inv_cancel]

/-- Pass a theta identity to the net after multiplication by the two
explicit unit factors. The entries J and Jb may be zero divisors. -/
theorem weighted_product (b : ℤ) (v : ι → ℤ) (g : Rˣ) (U x : ι → Rˣ)
    (y : ι → ι → Rˣ) {H J Jb : R} (hH : H * J = Jb) :
    ((quotientScale b v g U x y).val * H) * ((thetaScale v g U x y).val * J) =
      (thetaScale (dilate b v) g U x y).val * Jb := by
  rw [mul_mul_mul_comm, hH, ← Units.val_mul, quotient_mul]

/-- Taking J to be the theta series with its linear factor removed
characterizes the regular value, even if the original theta vanishes. -/
theorem regular_iff (b : ℤ) (v : ι → ℤ) (g : Rˣ) (U x : ι → Rˣ)
    (y : ι → ι → Rˣ) {H J Jb : R} (hJ : IsUnit J) (hH : H * J = Jb) (C : R) :
    C = (quotientScale b v g U x y).val * H ↔
      C * ((thetaScale v g U x y).val * J) =
        (thetaScale (dilate b v) g U x y).val * Jb := by
  rw [← weighted_product b v g U x y hH]
  exact ⟨fun h => congrArg (· * _) h, ((thetaScale v g U x y).isUnit.mul hJ).mul_right_cancel⟩

/-- At a relation, regularity specifies the answer without any cancellation
of a possibly zero net value. This includes the zero vector. -/
theorem at_relation (b : ℤ) (v : ι → ℤ) (g : Rˣ) (U x : ι → Rˣ)
    (y : ι → ι → Rˣ) (H : Rˣ → R) (hH : H 1 = (b:R)) (hv : argument v U = 1) :
    (quotientScale b v g U x y).val * H (argument v U) =
      (b:R) * (quotientScale b v g U x y).val := by
  rw [hv, hH, mul_comm]

theorem at_zero (b : ℤ) (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ)
    (H : Rˣ → R) (hH : H 1 = (b:R)) :
    (quotientScale b (fun _ => 0) g U x y).val * H (argument (fun _ => 0) U) = (b:R) := by
  simp [argument, quotient_zero, hH]

/-- A quotient law at Z passes to the two net values without division by
the theta series at Z. -/
theorem theta_quotient (b : ℤ) (v : ι → ℤ) (g : Rˣ) (U x : ι → Rˣ)
    (y : ι → ι → Rˣ) (Θ H : Rˣ → R) (hH : ∀ Z, H Z * Θ Z = Θ (Z^b)) :
    ((quotientScale b v g U x y).val * H (argument v U)) *
        ((thetaScale v g U x y).val * Θ (argument v U)) =
      (thetaScale (dilate b v) g U x y).val * Θ (argument (dilate b v) U) := by
  rw [argument_dilate]
  exact weighted_product b v g U x y (hH _)

lemma chooseTwo_neg (a : ℤ) : chooseTwo (-a) - chooseTwo a = a := by
  have h := twice_chooseTwo (-a)
  rw [neg_sq] at h
  have h' := twice_chooseTwo a
  omega

theorem quotient_neg (v : ι → ℤ) (g : G) (U x : ι → G) (y : ι → ι → G) :
    quotientScale (-1) v g U x y = argument v U := by
  simp [quotientScale, argument, chooseTwo_neg]

/-- The sign convention is fixed by Θ(Z⁻¹) = -Z⁻¹ Θ(Z), even at zeros. -/
theorem theta_odd (v : ι → ℤ) (g : Rˣ) (U x : ι → Rˣ)
    (y : ι → ι → Rˣ) (Θ : Rˣ → R) (hΘ : ∀ Z, Θ Z⁻¹ = -(↑Z⁻¹ : R) * Θ Z) :
    (thetaScale (dilate (-1) v) g U x y).val * Θ (argument (dilate (-1) v) U) =
      -((thetaScale v g U x y).val * Θ (argument v U)) := by
  rw [← quotient_mul, quotient_neg, argument_dilate, zpow_neg_one, hΘ,
    Units.val_mul, mul_mul_mul_comm, mul_neg, Units.mul_inv, neg_one_mul]

/-!
## Reconciliation with the value of the regular division polynomial

At Z_v = 1, the identity between unmodified theta values can lose all
information. Polarization instead computes the product of the two
neighboring values, and hence the power of X_v in the regular value.
-/

lemma chooseTwo_mul (b n : ℤ) :
    chooseTwo (b*n) = chooseTwo n * b^2 + n * chooseTwo b := by
  have h : 2 * chooseTwo (b*n) = 2 * (chooseTwo n * b^2 + n * chooseTwo b) := by
    rw [twice_chooseTwo, mul_add, ← mul_assoc, twice_chooseTwo,
      mul_left_comm (2 : ℤ) n, twice_chooseTwo]
    ring
  omega

lemma chooseTwo_pair (m n : ℤ) :
    chooseTwo (m+n) + chooseTwo (m-n) =
      (chooseTwo m + chooseTwo m) + (chooseTwo n + chooseTwo (-n)) := by
  have h : 2 * (chooseTwo (m+n) + chooseTwo (m-n)) =
      2 * ((chooseTwo m + chooseTwo m) + (chooseTwo n + chooseTwo (-n))) := by
    simp only [mul_add, twice_chooseTwo]
    ring
  omega

private lemma collect (a b c d e f : G) :
    a*b*c*(d*e*f) = (a*d)*(b*e)*(c*f) := by
  rw [mul_mul_mul_comm, mul_mul_mul_comm a]

omit [LinearOrder ι] in
lemma A_pair (v w : ι → ℤ) (i : ι) :
    A (v+w) i + A (v-w) i = (A v i + A v i) + (A w i + A w i) := by
  simp only [A, Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_sub_distrib]
  ring

omit [Fintype ι] in
lemma B_pair (v w : ι → ℤ) (i j : ι) :
    B (v+w) i j + B (v-w) i j = (B v i j + B v i j) + (B w i j + B w i j) := by
  by_cases h : i < j <;> simp [B, h]
  ring

theorem mixed_pair (v w : ι → ℤ) (x : ι → G) (y : ι → ι → G) :
    mixed (v+w) x y * mixed (v-w) x y = mixed v x y ^ 2 * mixed w x y ^ 2 := by
  unfold mixed
  rw [mul_mul_mul_comm, mul_pow, mul_pow, mul_mul_mul_comm ((∏ i, x i ^ A v i)^2)]
  simp only [sq, ← prod_mul_distrib, ← zpow_add, A_pair, B_pair]

private def core (v : ι → ℤ) (g : G) (U x : ι → G) (y : ι → ι → G) : G :=
  g ^ D v * (∏ i, U i ^ chooseTwo (v i)) * (mixed v x y)⁻¹

private lemma core_eq (v : ι → ℤ) (g : G) (U x : ι → G) (y : ι → ι → G) :
    thetaScale v g U x y = core v g U x y * g⁻¹ := by
  rw [thetaScale, core, zpow_sub, zpow_one, mul_right_comm _ g⁻¹, mul_right_comm _ g⁻¹]

/-- Isolate the correction due to the argument itself. -/
theorem quotient_power (b : ℤ) (v : ι → ℤ) (g : G) (U x : ι → G) (y : ι → ι → G) :
    quotientScale b v g U x y =
      (thetaScale v g U x y * g) ^ (b^2-1 : ℤ) * argument v U ^ chooseTwo b := by
  have hp : (∏ i, U i ^ (chooseTwo (b * v i) - chooseTwo (v i))) =
      (∏ i, U i ^ chooseTwo (v i)) ^ (b^2-1 : ℤ) * argument v U ^ chooseTwo b := by
    rw [argument, ← prod_zpow, ← prod_zpow, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, chooseTwo_mul,
      show chooseTwo (v i) * b^2 + v i * chooseTwo b - chooseTwo (v i) =
        chooseTwo (v i) * (b^2-1) + v i * chooseTwo b by ring]
  rw [quotientScale, hp, core_eq, inv_mul_cancel_right, core, mul_zpow, mul_zpow,
    inv_zpow, ← zpow_mul, mul_comm (D v), show (1-b^2 : ℤ) = -(b^2-1) by ring,
    zpow_neg, ← mul_assoc, mul_right_comm _ (argument v U ^ chooseTwo b)]

private lemma core_pair (v w : ι → ℤ) (g : G) (U x : ι → G) (y : ι → ι → G) :
    core (v+w) g U x y * core (v-w) g U x y =
      core v g U x y ^ 2 * (core w g U x y * core (dilate (-1) w) g U x y) := by
  have hg := mixed_pair v w (fun _ => g) (fun _ _ => g)
  simp only [mixed_const] at hg
  have hp : (∏ i, U i ^ chooseTwo ((v+w) i)) * (∏ i, U i ^ chooseTwo ((v-w) i)) =
      (∏ i, U i ^ chooseTwo (v i)) ^ 2 *
        ((∏ i, U i ^ chooseTwo (w i)) * (∏ i, U i ^ chooseTwo (dilate (-1) w i))) := by
    simp only [sq, ← prod_mul_distrib, ← zpow_add, Pi.add_apply, Pi.sub_apply,
      dilate, neg_one_mul, chooseTwo_pair]
  have hm : mixed (dilate (-1) w) x y = mixed w x y := by simp [mixed_dilate]
  have hd : D (dilate (-1) w) = D w := by simp [D_dilate]
  unfold core
  rw [collect, hg, hp, ← mul_inv, mixed_pair, mul_inv, ← inv_pow, ← inv_pow,
    hm, hd, mul_pow, mul_pow, collect (g ^ D w), collect ((g ^ D v)^2)]
  simp only [sq]

theorem scale_pair (v w : ι → ℤ) (g : G) (U x : ι → G) (y : ι → ι → G) :
    thetaScale (v+w) g U x y * thetaScale (v-w) g U x y =
      (thetaScale v g U x y * g) ^ 2 *
        (thetaScale w g U x y * thetaScale (dilate (-1) w) g U x y) := by
  simp only [core_eq, inv_mul_cancel_right]
  rw [mul_mul_mul_comm, core_pair,
    mul_mul_mul_comm (core w g U x y), mul_assoc]

omit [LinearOrder ι] in
lemma argument_add (v w : ι → ℤ) (U : ι → G) :
    argument (v+w) U = argument v U * argument w U := by
  simp only [argument, Pi.add_apply, zpow_add, prod_mul_distrib]

omit [LinearOrder ι] in
lemma argument_sub (v w : ι → ℤ) (U : ι → G) :
    argument (v-w) U = argument v U * argument (dilate (-1) w) U := by
  simp only [argument, Pi.sub_apply, zpow_sub, prod_mul_distrib, dilate, neg_one_mul, zpow_neg]

def value (v : ι → ℤ) (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ) (Θ : Rˣ → R) : R :=
  (thetaScale v g U x y).val * Θ (argument v U)

/-- At a relation the product of the neighboring values recovers X_v.
Any normalized index w with W_w = 1 may be used. -/
theorem neighbor_product (v w : ι → ℤ) (g : Rˣ) (U x : ι → Rˣ)
    (y : ι → ι → Rˣ) (Θ : Rˣ → R) (hΘ : ∀ Z, Θ Z⁻¹ = -(↑Z⁻¹ : R) * Θ Z)
    (hv : argument v U = 1) (hw : value w g U x y Θ = 1) :
    -(value (v+w) g U x y Θ * value (v-w) g U x y Θ) =
      ((thetaScale v g U x y * g)^2 : Rˣ).val := by
  unfold value at hw ⊢
  rw [argument_add, argument_sub, hv, one_mul, one_mul, mul_mul_mul_comm, ← Units.val_mul,
    scale_pair, Units.val_mul, Units.val_mul _ (thetaScale (dilate (-1) w) g U x y),
    mul_assoc, mul_mul_mul_comm, theta_odd w g U x y Θ hΘ, hw, one_mul, mul_neg_one,
    neg_neg]

/-- Agreement with b X_v^L for b²-1 = 2L. The same proof works in
positive characteristic, including when the image of b vanishes. -/
theorem regular_at_relation (b : ℤ) (L : ℕ) (hL : b^2-1 = 2*(L:ℤ))
    (v w : ι → ℤ) (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ)
    (Θ H : Rˣ → R) (hΘ : ∀ Z, Θ Z⁻¹ = -(↑Z⁻¹ : R) * Θ Z)
    (hH : H 1 = (b:R)) (hv : argument v U = 1) (hw : value w g U x y Θ = 1) :
    (quotientScale b v g U x y).val * H (argument v U) =
      (b:R) * (-(value (v+w) g U x y Θ * value (v-w) g U x y Θ)) ^ L := by
  rw [at_relation b v g U x y H hH hv, neighbor_product v w g U x y Θ hΘ hv hw,
    quotient_power, hv, one_zpow, mul_one, hL, zpow_mul, zpow_natCast, zpow_ofNat,
    Units.val_pow_eq_pow_val]

#print axioms twice_chooseTwo
#print axioms quadratic
#print axioms linear
#print axioms D_closed
#print axioms mixed_dilate
#print axioms mixed_linear
#print axioms mixed_quadratic
#print axioms half_powers
#print axioms sigma_scale
#print axioms sigma_theta
#print axioms quotient_eq
#print axioms quotient_comp
#print axioms regular_iff
#print axioms at_zero
#print axioms theta_quotient
#print axioms theta_odd
#print axioms quotient_power
#print axioms scale_pair
#print axioms neighbor_product
#print axioms regular_at_relation

end ECIdentity.Scales
