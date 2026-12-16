import ECSolve.TunedMachine
import ECSolve.TightDegreeEngine
import ECSolve.SizeRateTight
import ECSolve.SizeRateThreshold
import ECSolve.Gauss

/-!
# A quantitative comparison of digit policies

For one fixed main program, let k be its exponent on internal words of
length polynomial in B+(d+1)^(d+1). The upper-bound constant produced
by the time analysis is k max(1/t,t/2) on the multitape machine, and
twice that on one tape. Using the nearest integer ceiling for t = √2
improves these bounds by the same factor √2 over t = 1.

This is an optimization of these upper bounds with the same k. It is
neither an unconditional numerical value for k nor a runtime lower bound.
-/

namespace ECSolve.Tuned
open Primary TraceCRT.BinaryPT ECIdentity.Rate SizeRate Filter Real

theorem implementation : Implements improved := improved_verified Gauss.polynomial

theorem factor_one : factor 1 = 1 := by norm_num [factor]

theorem optimal : Optimal factor (√2) (√2 / 2) := by
  have h := envelope_balance (a := 1) (by positivity : 0 < √(2:ℝ))
    (by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)];norm_num)
  simpa only [factor,one_div] using! h

theorem decreased : factor (√2) < factor 1 := by
  rw [factor_one,optimal.value]
  have h : √(2 : ℝ) < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  linarith

/-- An executable policy and its complete solver. -/
def balanced : Policy (tunedDim 2 1) := schedule (by decide) (by decide)

def run (D : CurveInput) : Answer := Job.run improved (balanced.job D)

theorem run_eq (D : CurveInput) : run D = Algorithm.run D :=
  improved_run_eq (balanced.job D)

theorem correct (D : CurveInput) : Specification.correctPair D (run D).1 (run D).2 := by
  rw [run_eq]
  exact Algorithm.pair_correct D

theorem large_eventually {d : ℕ → ℕ} {t : ℝ} (h : Tuning d t) :
    ∀ᶠ q in atTop,
      TightDegree.poolSize (base (bitSpan q) (d (bitSpan q))) (d (bitSpan q)) < q := by
  filter_upwards [SizeRate.eventually_lt (tight_pool_rate h).field zero_lt_one] with q hq
  rw [Real.rpow_one] at hq
  rw [base_eq]
  exact_mod_cast hq

/-- The policy is chosen after the machine. The preparatory polynomial
may depend on the policy. The main exponent and program may not. -/
def Common (v : CurveInput → Answer) (k : ℕ) : Prop :=
  0 < k ∧ (∃ M : StackVM.Machine, Main M v k) ∧
  ∀ {d : ℕ → ℕ} {t : ℝ}, Policy d → Tuning d t → Timed v (k * factor t)

theorem uniform : ∃ k : ℕ, Common Algorithm.run k := by
  obtain ⟨M,k,hk,hM⟩ := compile (v := Algorithm.run) (output_program implementation)
  exact ⟨k,hk,⟨M,hM⟩,fun {_ _} p ht => hM.timed hk p ht⟩

theorem uniform_log :
    ∃ k : ℕ, 0 < k ∧ ∃ M : StackVM.Machine,
      Main M Algorithm.result k ∧
      ∀ {d : ℕ → ℕ} {t : ℝ}, Policy d → Tuning d t → Timed Algorithm.result (k * factor t) := by
  obtain ⟨M,k,hk,hM⟩ := compile (v := Algorithm.result) (result_program implementation)
  exact ⟨k,hk,M,hM,fun {_ _} p ht => hM.timed hk p ht⟩

theorem rate_improvement :
    ∃ k : ℕ, Common Algorithm.run k ∧
      Timed Algorithm.run (k:ℝ) ∧ Timed Algorithm.run ((k:ℝ) * (√2/2)) ∧
      (k:ℝ) * (√2/2) < (k:ℝ) ∧
      ∀ t : ℝ, 0 < t → (k:ℝ) * (√2/2) ≤ (k:ℝ) * factor t := by
  obtain ⟨k,hk⟩ := uniform
  have old := hk.2.2 (schedule (by decide : 0 < 1) (by decide : 0 < 1))
    (by simpa using tunedDim_tuning (by decide : 0 < 1) (by decide : 0 < 1) :
       Tuning (tunedDim 1 1) 1)
  have new := hk.2.2 balanced tunedDim_sqrt_two
  rw [factor_one,mul_one] at old
  rw [optimal.value] at new
  refine ⟨k,hk,old,new,?_,fun t ht =>
    mul_le_mul_of_nonneg_left (optimal.minimal t ht) (Nat.cast_nonneg _)⟩
  have hf := decreased
  rw [factor_one,optimal.value] at hf
  exact mul_lt_of_lt_one_right (by exact_mod_cast hk.1) hf

theorem one_tape : ∃ k : ℕ, 0 < k ∧ Specification.OrderAndSearchAt ((k:ℝ) * √2) := by
  obtain ⟨k,h,_,hT,_⟩ := rate_improvement
  have h₁ := hT.both
  rw [show 2 * ((k:ℝ) * (√2/2)) = k * √2 by ring] at h₁
  exact ⟨k,h.1,h₁⟩

theorem one_tape_log : ∃ k : ℕ, 0 < k ∧ Specification.SearchAt ((k:ℝ) * √2) := by
  obtain ⟨k,h,_,_,ht⟩ := uniform_log
  have h₁ := (ht balanced tunedDim_sqrt_two).logarithm
  rw [optimal.value,show 2 * ((k:ℝ) * (√2/2)) = k * √2 by ring] at h₁
  exact ⟨k,h,h₁⟩

end ECSolve.Tuned
