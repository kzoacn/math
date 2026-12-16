import ECSolve.PaperJoint

/-! # Integer precision for the joint reduction

The exponent for the smoothing error accounts for the entire ℓ¹ mass
of the frequency coefficients. Each width is charged its own bit count.
-/
noncomputable section
namespace ECSolve.Damping
open Finset Real Windows

variable {h d : ℕ} (a : Fin h → Axis)

def weightBits (s r : ℕ) := ∑ i, (Nat.clog 2 (a i).width + (r + 5*s))

theorem weightBound_le (s r : ℕ) :
    weightBound a (π*s) (2^r) ≤ (2:ℝ)^weightBits a s r := by
  rw [weightBound, weightBits, ← Finset.prod_pow_eq_pow_sum]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  rw [pow_add, pow_add]
  have he : ((a i).width : ℝ) ≤ 2 ^ Nat.clog 2 (a i).width := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (a i).width
  exact mul_le_mul he (mul_le_mul_of_nonneg_left (exp_pi s).2 (by positivity))
    (by positivity) (by positivity)

def windowBits (d p b r : ℕ) :=
  weightBits a (precision h p b r) r + b + d + p + 7

theorem smoothing_guard (p b r : ℕ) :
    weightBound a (π*precision h p b r) (2^r) *
      (2^b * ((d:ℝ) * (4 * exp (-4*π*windowBits a d p b r)))) ≤ 1 / (2:ℝ)^(p+5) := by
  let P := windowBits a d p b r
  have ht : Real.exp (-4*π*P) ≤ 1 / (2:ℝ)^P := by
    have hl : -4*π*(P:ℝ) ≤ -(π*P) := by nlinarith [mul_nonneg pi_pos.le (Nat.cast_nonneg P)]
    refine (exp_le_exp.mpr hl).trans ?_
    rw [Real.exp_neg, one_div]
    exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr (exp_pi P).1
  have hd : (d:ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n:=d)).le
  refine (mul_le_mul (weightBound_le a _ r)
    (mul_le_mul_of_nonneg_left (mul_le_mul hd (mul_le_mul_of_nonneg_left ht (by norm_num))
      (by positivity) (by positivity)) (by positivity)) (by positivity) (by positivity)).trans ?_
  unfold P windowBits
  simp only [pow_add]
  field_simp
  norm_num

variable {Z : Type*} (J : Z → Fin h → ℕ) (u : Z → ℂ) (w : Fin d → Interval) (x : Z → Fin d → ℤ)

def reduced (p b r : ℕ) :=
  jointTransform a (π*precision h p b r) J u w x (windowBits a d p b r)

theorem reduced_error (hh : 0 < h) (p b r : ℕ)
    (hw : ∀ i, ∀ j < (a i).width, ‖(a i).weight j‖ ≤ 2^r)
    (hs : Summable (mass a π J u)) (hb : ∑' z, mass a π J u z ≤ 2^b) :
    ‖reduced a J u w x p b r - exactSum a J (masked u w x)‖ ≤ 1 / (2:ℝ)^(p+4) := by
  have hp : 0 < windowBits a d p b r := Nat.add_pos_right _ (by decide)
  refine (joint_error_bound a J u w x hh p b r hp hw hs hb).trans ?_
  refine (add_le_add (smoothing_guard a p b r) le_rfl).trans_eq ?_
  rw [pow_add, pow_add]
  ring

end ECSolve.Damping
