import ECSolve.PaperDamping
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Guard bits and signed Fourier coefficients for §6.3 -/
noncomputable section
namespace ECSolve.Damping
open Real Finset

variable {h : ℕ} (a : Fin h → Axis) {A τ : ℝ}

theorem Axis.coeff_mass (v : Axis) (m : ℕ) (ha : 0 ≤ A) (ht : 0 ≤ τ)
    (hw : ∀ i < v.width, ‖v.weight i‖ ≤ A) :
    ∑ b, ‖v.coeff m τ b‖ ≤ v.width * (A * Real.exp τ) := by
  let s := univ.filter (fun j : ZMod (v.period m) => j.val < v.width)
  have hc : s.card ≤ v.width := by
    rw [← card_range v.width]
    exact card_le_card_of_injOn ZMod.val
      (fun _ hj => mem_range.mpr (mem_filter.mp hj).2) (ZMod.val_injective _).injOn
  have hb (b : ZMod (v.period m)) :
      ‖ZMod.dft (v.table m τ) b‖ ≤ v.width * (A * Real.exp τ) := by
    rw [ZMod.dft_apply]
    refine (norm_sum_le _ _).trans ?_
    simp only [smul_eq_mul, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
    rw [← sum_subset (subset_univ s) (by
      intro j _ hj
      have ht' : ¬ j.val < v.width := fun hj' => hj (mem_filter.mpr ⟨mem_univ _,hj'⟩)
      simp [Axis.table, Axis.target, ht'])]
    refine (sum_le_card_nsmul s _ _ (fun j _ => v.table_norm m τ ha ht hw j)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  simp only [Axis.coeff, norm_mul, norm_inv, Complex.norm_natCast, ← Finset.mul_sum]
  have hp : 0 < (v.period m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  refine (mul_le_mul_of_nonneg_left (sum_le_card_nsmul univ _ _ (fun b _ => hb b))
    (inv_nonneg.mpr hp.le)).trans ?_
  rw [card_univ, ZMod.card, nsmul_eq_mul, inv_mul_cancel_left₀ hp.ne']

theorem weight_mass (ha : 0 ≤ A) (ht : 0 ≤ τ)
    (hw : ∀ i, ∀ j < (a i).width, ‖(a i).weight j‖ ≤ A) :
    ∑ b, ‖weight a τ b‖ ≤ ∏ i, ((a i).width : ℝ) * (A * Real.exp τ) := by
  simp only [weight, norm_prod]
  rw [← Fintype.prod_sum (fun i b => ‖(a i).coeff h τ b‖)]
  exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
    (fun i _ => (a i).coeff_mass h ha ht (hw i))

def precision (h p b r : ℕ) := p + b + h*r + 12

theorem exp_pi (n : ℕ) :
    (2:ℝ)^n ≤ Real.exp (π*n) ∧ Real.exp (π*n) ≤ (2:ℝ)^(5*n) := by
  rw [Real.exp_mul_natCast, pow_mul]
  constructor
  · exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp π, Real.pi_gt_three]) _
  · apply pow_le_pow_left₀ (Real.exp_pos _).le
    apply (Real.exp_le_exp.mpr (show π ≤ 5 * log 2 by
      linarith [Real.pi_lt_d2, Real.log_two_gt_d9])).trans
    simpa [Real.exp_log (by norm_num : (0:ℝ) < 2)] using (Real.exp_natCast_mul 5 (log 2)).le

theorem dyadic_loss (hh : 0 < h) (p b r : ℕ) :
    2^b * loss h (π * precision h p b r) (2^r) ≤ 1 / (2:ℝ)^(p+5) := by
  have ht : 0 ≤ π * (precision h p b r:ℝ) := by positivity
  have hl : (1:ℝ) ≤ h := by exact_mod_cast hh
  have he : Real.exp (-3*(π * precision h p b r)*h) ≤
      1 / (2:ℝ)^precision h p b r := by
    rw [one_div]
    refine (Real.exp_le_exp.mpr (show -3*(π * (precision h p b r:ℝ))*h ≤
      -(π * (precision h p b r:ℝ)) by nlinarith)).trans ?_
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (exp_pi _).1
  unfold loss
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity))
    (by positivity)).trans ?_
  rw [← pow_mul, ← mul_assoc, ← pow_add, ← mul_div_assoc, mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold precision; rw [Nat.mul_comm r]; omega)

variable {Z : Type*} (J : Z → Fin h → ℕ) (u : Z → ℂ)

theorem dyadic_error (hh : 0 < h) (p b r : ℕ)
    (hw : ∀ i, ∀ j < (a i).width, ‖(a i).weight j‖ ≤ 2^r)
    (hs : Summable (mass a π J u)) (hb : ∑' z, mass a π J u z ≤ 2^b) :
    ‖transform a (π * precision h p b r) J u - exactSum a J u‖ ≤ 1 / (2:ℝ)^(p+5) := by
  let t := π * (precision h p b r : ℝ)
  have h₁ : (1:ℝ) ≤ precision h p b r := by exact_mod_cast (by unfold precision; omega :
    1 ≤ precision h p b r)
  have ht : π ≤ t := le_mul_of_one_le_right Real.pi_pos.le h₁
  have hm (z : Z) : mass a t J u z ≤ mass a π J u z := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg a _))
  have hs' := Summable.of_nonneg_of_le (fun z => by unfold mass; positivity) hm hs
  exact (error_bound a t J u (Real.pi_pos.le.trans ht) (by positivity) hw hs').trans
    ((mul_le_mul_of_nonneg_right ((hs'.tsum_le_tsum hm hs).trans hb)
      (by unfold loss; positivity)).trans (dyadic_loss hh p b r))

end ECSolve.Damping
