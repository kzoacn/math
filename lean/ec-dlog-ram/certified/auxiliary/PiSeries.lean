import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Log

/-!
# A rational approximation to π

The tangent addition identity gives π/4 = arctan(1/2) + arctan(1/3).
Both partial sums below have a linear number of terms, with a geometric
bound for the absolute tail. All operations in the definition of the
approximation are finite rational arithmetic.
-/

namespace BinaryEC.PiSeries

def term (q n : ℕ) : ℚ :=
  (-1:ℚ)^n * (1/(q:ℚ))^(2*n+1) / ((2*n+1:ℕ):ℚ)

def partialSum (q N : ℕ) : ℚ := ∑ i ∈ Finset.range N, term q i

def length (P : ℕ) : ℕ := 25*P+3

def approx (P : ℕ) : ℚ := 4 * (partialSum 2 (length P) + partialSum 3 (length P))

theorem pi_identity :
    Real.pi = 4 * (Real.arctan (1/2) + Real.arctan (1/3)) := by
  rw [Real.arctan_add (by norm_num),
      show ((1:ℝ)/2+1/3)/(1-1/2*(1/3)) = 1 by norm_num, Real.arctan_one]
  ring

/-- For q ≥ 2 the n-th absolute term is at most (1/2)^(2n+1). -/
theorem term_bound {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ‖(term q n : ℝ)‖ ≤ ((1:ℝ)/2)^(2*n+1) := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hx : (1:ℝ)/q ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hq'
  have hd : (1:ℝ) ≤ ((2*n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
  rw [term]
  push_cast
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_self (by positivity) (by push_cast at hd; exact hd)).trans
    (pow_le_pow_left₀ (by positivity) hx _)

theorem partial_error {q : ℕ} (hq : 2 ≤ q) (N : ℕ) :
    |Real.arctan (1/(q:ℝ)) - (partialSum q N:ℝ)| ≤ 1 / (2:ℝ)^(2*N) := by
  have hx : ‖(1:ℝ)/q‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ q by exact_mod_cast hq)) (by norm_num)
  have hf : HasSum (fun n => (term q n:ℝ)) (Real.arctan (1/(q:ℝ))) := by
    simpa [term] using Real.hasSum_arctan hx
  have ht := (hasSum_nat_add_iff' N).mpr hf
  have hg := (hasSum_geometric_of_lt_one (r := ((1:ℝ)/2)^2) (by norm_num) (by norm_num)).mul_left
    (((1:ℝ)/2)^(2*N+1))
  rw [partialSum,Rat.cast_sum, ← Real.norm_eq_abs]
  refine (ht.norm_le_of_bounded hg ?_).trans ?_
  · intro i
    refine (term_bound hq _).trans ?_
    rw [← pow_mul,← pow_add,show 2*(i+N)+1 = 2*N+1+2*i by omega]
  · rw [pow_succ,one_div_pow, mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)

theorem error_bound (P : ℕ) :
    |Real.pi - (approx P:ℝ)| ≤ 1 / (2:ℝ)^(50*P) / 8 := by
  have ha := partial_error (q := 2) (by decide) (length P)
  have hb := partial_error (q := 3) (by decide) (length P)
  norm_num only [Nat.cast_ofNat] at ha hb
  rw [approx, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, pi_identity, ← mul_sub,
    add_sub_add_comm, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ha hb))
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [show 2*length P = 50*P+6 by unfold length; omega, pow_add]
  exact le_of_eq (by ring)

theorem spec (P : ℕ) :
    0 < (approx P:ℝ) ∧ (approx P:ℝ) < 4 ∧
      |Real.pi - (approx P:ℝ)| < 1/(2:ℝ)^(50*P) := by
  have h := error_bound P
  have hp : 0 < 1/(2:ℝ)^(50*P) := by positivity
  have hu : 1/(2:ℝ)^(50*P) ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  obtain ⟨hl,hr⟩ := abs_le.mp h
  exact ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_lt_d2],by linarith⟩

section Size

private theorem den_mul_le (a b : ℚ) : (a*b).den ≤ a.den * b.den :=
  Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.mul_den_dvd a b)

private theorem den_add_le (a b : ℚ) : (a+b).den ≤ a.den * b.den :=
  Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) (Rat.add_den_dvd a b)

private theorem den_reciprocal (m : ℕ) (hm : 0 < m) :
    ((m:ℚ)⁻¹).den = m := by
  simp [Rat.den_inv, Rat.num_natCast, hm.ne']

theorem term_den_bound {q : ℕ} (hq : 2 ≤ q) (hq' : q ≤ 3) (n : ℕ) :
    (term q n).den ≤ 2^(3*(2*n+1)) := by
  have h₁ : ((-1:ℚ)^n).den = 1 := by
    rw [Rat.den_pow, show (-1:ℚ).den = 1 by decide,one_pow]
  have h₂ : (((1:ℚ)/q)^(2*n+1)).den = q^(2*n+1) := by
    rw [Rat.den_pow, one_div, den_reciprocal q (by omega)]
  unfold term
  rw [div_eq_mul_inv (_ * _)]
  refine (den_mul_le _ _).trans ?_
  refine (Nat.mul_le_mul_right _ (den_mul_le _ _)).trans ?_
  rw [h₁,h₂,one_mul,den_reciprocal _ (by omega)]
  calc
    _ ≤ 4^(2*n+1) * 2^(2*n+1) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) Nat.lt_two_pow_self.le
    _ = _ := by rw [← mul_pow,pow_mul]; rfl

theorem partial_den_bound {q : ℕ} (hq : 2 ≤ q) (hq' : q ≤ 3) (N : ℕ) :
    (partialSum q N).den ≤ 2^(3*N^2) := by
  induction N with
  | zero => simp [partialSum]
  | succ N ih =>
    rw [partialSum, Finset.sum_range_succ]
    refine (den_add_le _ _).trans ?_
    refine (Nat.mul_le_mul ih (term_den_bound hq hq' N)).trans ?_
    rw [← pow_add,show 3*N^2+3*(2*N+1) = 3*(N+1)^2 by ring]

theorem den_bound (P : ℕ) : (approx P).den ≤ 2^(6*(length P)^2) := by
  unfold approx
  refine (den_mul_le _ _).trans ?_
  rw [show (4:ℚ).den = 1 by decide,one_mul]
  refine (den_add_le _ _).trans ?_
  refine (Nat.mul_le_mul (partial_den_bound (q := 2) (by decide) (by decide) (length P))
    (partial_den_bound (q := 3) (by decide) (by decide) (length P))).trans ?_
  rw [← pow_add,show 3*(length P)^2+3*(length P)^2 = 6*(length P)^2 by ring]

private theorem rational_num_bound (q : ℚ) (h : |(q:ℝ)| < 4) :
    q.num.natAbs < 4*q.den := by
  have hp : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def,abs_div,abs_of_pos hp] at h
  have hh : |q.num| < 4*(q.den:ℤ) := by exact_mod_cast (div_lt_iff₀ hp).mp h
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hh
  omega

theorem term_num_bound {q : ℕ} (hq : 2 ≤ q) (hq' : q ≤ 3) (n : ℕ) :
    (term q n).num.natAbs < 2^(3*(2*n+1)+2) := by
  have h := term_bound hq n
  rw [Real.norm_eq_abs] at h
  have hu : ((1:ℝ)/2)^(2*n+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn := rational_num_bound (term q n) (h.trans_lt (by linarith))
  rw [pow_add, mul_comm, show (2:ℕ)^2 = 4 by decide]
  exact hn.trans_le (Nat.mul_le_mul_left _ (term_den_bound hq hq' n))

theorem partial_num_bound {q : ℕ} (hq : 2 ≤ q) (hq' : q ≤ 3) (N : ℕ) :
    (partialSum q N).num.natAbs < 2^(3*N^2+2) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (partial_error hq N)
  obtain ⟨h₃,h₄⟩ := Real.arctan_mem_Ioo (1/(q:ℝ))
  have hu : 1/(2:ℝ)^(2*N) ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hm : |(partialSum q N:ℝ)| < 4 := by
    apply abs_lt.mpr
    constructor <;> linarith [Real.pi_lt_four]
  have hn := rational_num_bound (partialSum q N) hm
  rw [pow_add, mul_comm, show (2:ℕ)^2 = 4 by decide]
  exact hn.trans_le (Nat.mul_le_mul_left _ (partial_den_bound hq hq' N))

theorem num_bound (P : ℕ) : (approx P).num.natAbs < 2^(6*(length P)^2+2) := by
  have h := spec P
  have hn := rational_num_bound (approx P) (by rw [abs_of_pos h.1]; exact h.2.1)
  rw [pow_add, mul_comm, show (2:ℕ)^2 = 4 by decide]
  exact hn.trans_le (Nat.mul_le_mul_left _ (den_bound P))

/-- The reduced numerator and denominator both fit in a quadratic
number of binary digits. -/
theorem size_bound (P : ℕ) :
    (approx P).num.natAbs < 2^(6*(25*P+3)^2+2) ∧
    (approx P).den < 2^(6*(25*P+3)^2+2) :=
  ⟨num_bound P, (den_bound P).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by unfold length; omega))⟩

end Size

#print axioms spec
#print axioms size_bound

end BinaryEC.PiSeries
