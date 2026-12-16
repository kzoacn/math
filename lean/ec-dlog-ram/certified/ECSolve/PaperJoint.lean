import ECSolve.PaperWindows

/-! # Combining the congruence transform and the joint windows

Smoothing is performed on each response after the congruence reduction.
All infinite sums are justified by a common summable majorant. -/
noncomputable section
namespace ECSolve.Windows
open Real Finset

variable {d : ℕ} (w : Fin d → Interval) (P : ℕ)
variable {Z : Type*} (x : Z → Fin d → ℤ) (v : Z → ℂ)

def restricted := ∑' z, v z * (indicator w (x z) : ℂ)
def groupSum (b : Group w P) := ∑' z, v z * (component w P b (x z) : ℂ)

theorem norm_indicator (y : Fin d → ℤ) : ‖(indicator w y : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, indicator, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => (w i).cut_bound _)

theorem norm_component (b : Group w P) (y : Fin d → ℤ) :
    ‖(component w P b y : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, component, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => (w i).piece_bound _ _ _)

theorem grouped (hv : Summable (fun z => ‖v z‖)) :
    ∑ b, groupSum w P x v b = ∑' z, v z * (blurred w P (x z) : ℂ) := by
  have hs (b : Group w P) : Summable (fun z => v z * (component w P b (x z) : ℂ)) := by
    apply Summable.of_norm_bounded hv
    intro z
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_component w P b _)
  unfold groupSum
  rw [← Summable.tsum_finsetSum (fun b _ => hs b)]
  exact tsum_congr fun z => by rw [joint, Complex.ofReal_sum, Finset.mul_sum]

theorem grouped_error (hp : 0 < P) (hv : Summable (fun z => ‖v z‖)) :
    ‖(∑ b, groupSum w P x v b) - restricted w x v‖ ≤
      (∑' z, ‖v z‖) * (d * (4 * exp (-4*π*P))) := by
  have hf : Summable (fun z => v z * (blurred w P (x z) : ℂ)) := by
    apply Summable.of_norm_bounded hv
    intro z
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, blurred, abs_prod]
    exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀
      (fun _ _ => abs_nonneg _) (fun i _ => (w i).soft_bound _ _))
  have hg : Summable (fun z => v z * (indicator w (x z) : ℂ)) := by
    apply Summable.of_norm_bounded hv
    intro z
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_indicator w _)
  rw [grouped w P x v hv, restricted, ← hf.tsum_sub hg, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm (hf.sub hg).norm).trans
    (Summable.tsum_le_tsum ?_ (hf.sub hg).norm (hv.mul_right _))
  intro z
  simp only [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (joint_error w P hp _) (norm_nonneg _)

end ECSolve.Windows

namespace ECSolve.Damping
open Real Finset Windows

variable {Z : Type*} {h d : ℕ} (a : Fin h → Axis) (τ : ℝ)
  (J : Z → Fin h → ℕ) (u : Z → ℂ) (w : Fin d → Interval) (x : Z → Fin d → ℤ)

def masked (z : Z) := u z * (indicator w (x z) : ℂ)

theorem masked_le (z : Z) :
    mass a τ J (masked u w x) z ≤ mass a τ J u z := by
  unfold mass masked
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (norm_indicator w _)) (exp_pos _).le

theorem response_eq (b : Frequency a) :
    response a τ J (masked u w x) b = restricted w x (integrand a τ J u b) := by
  apply tsum_congr
  intro z
  unfold integrand masked
  ring

def jointTransform (P : ℕ) :=
  ∑ b : Frequency a, weight a τ b * ∑ g, groupSum w P x (integrand a τ J u b) g

theorem smoothing_error {P : ℕ} (hp : 0 < P) (ht : 0 ≤ τ)
    (hs : Summable (mass a τ J u)) :
    ‖jointTransform a τ J u w x P - transform a τ J (masked u w x)‖ ≤
      (∑ b, ‖weight a τ b‖) * ((∑' z, mass a τ J u z) * (d * (4 * exp (-4*π*P)))) := by
  rw [jointTransform, transform, ← sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro b _
  rw [← mul_sub, norm_mul, response_eq]
  have hm := integrand_bound a τ J u ht b
  have hv := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm hs
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (grouped_error w P x _ hp hv).trans ?_
  exact mul_le_mul_of_nonneg_right (hv.tsum_le_tsum hm hs) (by positivity)

def weightBound (A : ℝ) := ∏ i, ((a i).width : ℝ) * (A * exp τ)

theorem joint_error_bound (hh : 0 < h) (p b r : ℕ) {P : ℕ} (hp : 0 < P)
    (hw : ∀ i, ∀ j < (a i).width, ‖(a i).weight j‖ ≤ 2^r)
    (hs : Summable (mass a π J u)) (hb : ∑' z, mass a π J u z ≤ 2^b) :
    let t := π * (precision h p b r : ℝ)
    ‖jointTransform a t J u w x P - exactSum a J (masked u w x)‖ ≤
      weightBound a t (2^r) * (2^b * (d * (4 * exp (-4*π*P)))) + 1 / (2:ℝ)^(p+5) := by
  intro t
  have h₁ : (1:ℝ) ≤ precision h p b r := by exact_mod_cast (by unfold precision; omega :
    1 ≤ precision h p b r)
  have ht : π ≤ t := le_mul_of_one_le_right Real.pi_pos.le h₁
  have htt := Real.pi_pos.le.trans ht
  have hm (z : Z) : mass a t J u z ≤ mass a π J u z := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg a _))
  have hs' := Summable.of_nonneg_of_le (fun z => by unfold mass; positivity) hm hs
  have hmask := masked_le a π J u w x
  have hs₀ := Summable.of_nonneg_of_le (fun z => by unfold mass; positivity) hmask hs
  refine (norm_sub_le_norm_sub_add_norm_sub _ (transform a t J (masked u w x)) _).trans
    (add_le_add ?_ (dyadic_error a J _ hh p b r hw hs₀ ((hs₀.tsum_le_tsum hmask hs).trans hb)))
  refine (smoothing_error a t J u w x hp htt hs').trans ?_
  exact mul_le_mul (weight_mass a (by positivity) htt hw)
    (mul_le_mul_of_nonneg_right ((hs'.tsum_le_tsum hm hs).trans hb) (by positivity))
    (by have hn : 0 ≤ ∑' z, mass a t J u z := tsum_nonneg fun _ => by unfold mass; positivity
        positivity)
    (by unfold weightBound; exact prod_nonneg fun _ _ => by positivity)

end ECSolve.Damping
