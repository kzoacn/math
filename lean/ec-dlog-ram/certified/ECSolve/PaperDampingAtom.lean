import ECSolve.PaperGramRunAtom
import ECSolve.PaperGridRound

namespace ECSolve.Damping
open Gaussian.Gram BinaryEC.Duplication
open scoped Real

def amplified (k s : ℕ) (x y : ℚ) : ℚ × ℚ :=
  let n := k + 5*s + 5*s + 2
  let a := evalAtom n 0 y
  let d := realDecay n x
  (a.1/d,a.2/d)

theorem amplified_eq (k s : ℕ) (x y : ℚ) :
    toC (amplified k s x y) =
      toC (evalAtom (k+5*s+5*s+2) 0 y) / (realDecay (k+5*s+5*s+2) x:ℂ) := by
  rw [← Complex.ofReal_ratCast]
  apply Complex.ext <;> simp [toC,amplified]

private theorem ratio_error (a d z t : ℂ) (M R : ℝ) (hm : 1 ≤ M) (hr : 1 ≤ R)
    (ht : ‖t*z‖ = 1) (hz : ‖z‖ ≤ M)
    (hd : ‖t-d‖ ≤ 1/(R*M*M*4)) (ha : ‖a‖ ≤ 1/(R*M*M*4)) :
    ‖a‖ + ‖t-d‖ * ‖z‖ ≤ ‖d‖ / R := by
  have hm' : 0 < M := by linarith
  have hr' : 0 < R := by linarith
  have h₁ : 1 ≤ ‖t‖*M := by
    simpa only [← norm_mul,ht] using mul_le_mul_of_nonneg_left hz (norm_nonneg t)
  have h₂ : 1/(R*M*M*4) ≤ 1/(4*M) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ R*M by nlinarith) hm'.le]
  have h₃ : 1/(2*M) ≤ ‖d‖ := by
    have ht' : 1/M ≤ ‖t‖ := (div_le_iff₀ hm').mpr h₁
    have hh := norm_sub_norm_le t d
    have h4 : 1/(4*M) + 1/(2*M) ≤ 1/M := by field_simp; norm_num
    linarith
  refine (add_le_add ha (mul_le_mul hd hz (norm_nonneg _) (by positivity))).trans
    (le_trans ?_ (div_le_div_of_nonneg_right h₃ hr'.le))
  field_simp
  linarith

theorem amplified_error (k s : ℕ) (x y : ℚ) (hx : 0 ≤ x) (hs : x ≤ s) :
    ‖toC (amplified k s x y) - wave (y:ℝ) * (Real.exp (π*(x:ℝ)):ℂ)‖ ≤ 1/(2:ℝ)^k := by
  let n := k+5*s+5*s+2
  let a := toC (evalAtom n 0 y)
  let d := (realDecay n x:ℂ)
  let t := decay (x:ℝ)
  let z := wave (y:ℝ) * (Real.exp (π*(x:ℝ)):ℂ)
  have ht : t*z = wave (y:ℝ) := by
    unfold z; rw [mul_left_comm]
    simp [t,decay,← Complex.exp_add]
  have hz : ‖z‖ ≤ (2:ℝ)^(5*s) := by
    unfold z; rw [norm_mul,wave_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hs : (x:ℝ) ≤ s) Real.pi_pos.le)).trans (exp_pi s).2
  have hd := decay_error n x hx
  have ha := evalAtom_error n 0 y le_rfl
  simp only [Rat.cast_zero,decay,mul_zero,Real.exp_zero,Complex.ofReal_one,one_mul] at ha
  have hne : ‖t-d‖ ≤ 1/((2:ℝ)^k*2^(5*s)*2^(5*s)*4) := by
    simpa only [n,pow_add,show (2:ℝ)^2=4 by norm_num] using hd
  have hae : ‖a-wave (y:ℝ)‖ ≤ 1/((2:ℝ)^k*2^(5*s)*2^(5*s)*4) := by
    apply ha.trans
    apply one_div_le_one_div_of_le (by positivity)
    simpa only [Nat.succ_eq_add_one,n,pow_add,show (2:ℝ)^2=4 by norm_num] using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ n))
  rw [amplified_eq]
  change ‖a/d-z‖ ≤ _
  by_cases hn : d = 0
  · have hh : (1:ℝ) ≤ ‖t‖ * 2^(5*s) := by
      simpa [← norm_mul,ht,wave_norm] using mul_le_mul_of_nonneg_left hz (norm_nonneg t)
    rw [hn,sub_zero] at hne
    have hu := mul_le_mul_of_nonneg_right hne (by positivity : 0 ≤ (2:ℝ)^(5*s))
    have hl : 1/((2:ℝ)^k*2^(5*s)*2^(5*s)*4)*2^(5*s) < 1 := by
      field_simp
      nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k+5*s),pow_add (2:ℝ) k (5*s)]
    linarith
  rw [div_sub' hn,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),one_div,inv_mul_eq_div]
  rw [show a-d*z = a-wave (y:ℝ)+(t-d)*z by rw [← ht]; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact ratio_error _ _ _ _ _ _ (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    (by rw [ht,wave_norm]) hz hne hae
end ECSolve.Damping
