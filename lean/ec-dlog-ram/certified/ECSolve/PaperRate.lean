import ECSolve.TunedMachine
import ECSolve.SizeRateTight

/-!
# Grouped digits and the search bound of December 15, §§1.2 and 9

The numerical rate is unconditional for the cost expression. Applying it to
an algorithm requires bounds on the work actually performed. All costs can
be counted in any one fixed unit. The final corollary uses tape transitions.
-/

namespace ECSolve.PaperRate
open Real Filter ECIdentity.Rate SizeRate TraceCRT.BinaryPT Primary

theorem optimum : Optimal (profile 6 (1/2) 12) (√12) (√12) := by
  apply profile_optimal (by positivity) (by norm_num) _ (by norm_num) (by positivity)
  · rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
    norm_num
  · rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 12)]
    norm_num

def dimension := tunedDim 12 1

theorem tuning : Tuning dimension (√12) := by
  simpa [dimension] using tunedDim_tuning (by decide : 0 < 12) (by decide : 0 < 1)

/-- B^g with a = ceil(sqrt n), g = ceil(a/d). -/
def radixY (d n : ℕ) := Tuned.base n (ceilSqrt n) ^ ceilQuot (ceilSqrt n) d

theorem radix_eq_grouped (d n : ℕ) : radixY d n = groupedBase n d := by
  have he : ceilSqrt n = smallDim n := by
    simpa [smallDim] using ceilSqrt_natCeil (n:ℝ)
  rw [radixY, he, Tuned.base_eq, ceilQuot_eq]
  rfl

variable {d : ℕ → ℕ} {t : ℝ}

theorem radix_rate (h : Tuning d t) :
    ScaleRate (fun n => radixY (d n) n) t⁻¹ := by
  simp only [radix_eq_grouped]
  exact ⟨fun _ _ => by unfold groupedBase oddBase; positivity, h.groupedBase_ratio⟩

/-- A fixed polynomial in log n per dimension is lower order. -/
theorem log_power_rate (h : Tuning d t) :
    ScaleRate (fun n => Nat.clog 2 n ^ d n) 0 := by
  refine ⟨fun n hn => Nat.pow_pos (Nat.clog_pos (by decide) hn), ?_⟩
  have hl := h.dim_ratio.mul clog_log_ratio
  rw [mul_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' := zero_lt_one.trans_le (log₂_ge_one hn)
  have hs := zero_lt_one.trans_le (scale_ge_one hn)
  rw [Nat.cast_pow, logb_pow]
  field_simp

/-- The interval work has growth n^((1/2+o(1))d). -/
def windows (r d n : ℕ) := (d+1)^(d+1) * (Nat.clog 2 n ^ d)^r

theorem windows_rate (h : Tuning d t) (r : ℕ) :
    ScaleRate (fun n => windows r (d n) n) (t/2) :=
  mul_left (dimPower_rate h) (zero_pow (log_power_rate h) r)

def overhead (k n : ℕ) := (2 ^ ceilSqrt n)^k

theorem overhead_rate (k : ℕ) : ScaleRate (overhead k) 0 := by
  apply zero_pow (F := fun n => 2 ^ ceilSqrt n)
  refine ⟨fun _ _ => by positivity, ?_⟩
  simp only [Nat.cast_pow, Nat.cast_ofNat, logb_pow, log₂_two, mul_one]
  have hu := sqrt_over_scale.add (scale_atTop.const_div_atTop 1)
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' sqrt_over_scale hu ?_ ?_
  · exact Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (ceilSqrt_real n).1 (sqrt_nonneg _)
  · exact Eventually.of_forall fun n => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (ceilSqrt_real n).2 (sqrt_nonneg _)

/-- Equation (9.1), with an integer allowance for all lower order work. -/
def budget (d : ℕ → ℕ) (k r n : ℕ) :=
  let Y := radixY (d n) n
  overhead k n * (Y^6 * windows r (d n) n + Y^12)

theorem budget_rate (h : Tuning d t) (k r : ℕ) :
    ScaleRate (budget d k r) (profile 6 (1/2) 12 t) := by
  have hy := radix_rate h
  refine retag (mul_right (overhead_rate k)
    (((hy.pow 6).mul (windows_rate h r)).add (hy.pow 12))) ?_
  norm_num [profile, div_eq_mul_inv, mul_comm]

theorem clock_rate (k r : ℕ) :
    Specification.rate (fun q => budget dimension k r (bitSpan q)) (√12) := by
  have h := retag (budget_rate tuning k r) optimum.value
  exact ⟨h.field, fun _ hε => h.upper hε⟩

end ECSolve.PaperRate
