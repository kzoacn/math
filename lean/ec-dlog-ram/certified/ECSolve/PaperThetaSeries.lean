import ECSolve.PaperThetaFinite

noncomputable section
namespace ECSolve.ShortBox.Theta
open Finset UpperHalfPlane Function Filter
open scoped Manifold Topology
variable {A : ℕ} (z : Label A 1)

theorem binary_bound (j : ℕ) : (slice z j).card ≤ (2*j+1)^2 := by
  unfold slice fiber ball
  refine (card_filter_le _ _).trans
    ((card_filter_le _ _).trans ((card_filter_le _ _).trans ?_))
  simp only [card_product,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
    Int.card_Icc,pow_one]
  rw [show ((j:ℤ)+1 - -(j:ℤ)).toNat = 2*j+1 by omega,sq]

def series (q : ℂ) := ∑' j, (coeff A z j : ℂ)*q^j

theorem converges {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun j => (coeff A z j : ℂ) • q^j) (series z q) := by
  apply Summable.hasSum
  have hg := (summable_pow_mul_geometric_of_norm_lt_one 2
    (show ‖‖q‖‖ < 1 by simpa using hq)).mul_left 9
  apply Summable.of_norm_bounded_eventually hg
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with j hj
  change ‖(((slice z j).card:ℚ):ℂ)*q^j‖ ≤ _
  rw [norm_mul,norm_pow,Rat.cast_natCast,Complex.norm_natCast,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : (slice z j).card ≤ 9*j^2 := (binary_bound z j).trans (by nlinarith)
  exact_mod_cast h

theorem analytic_series :
    HasFPowerSeriesOnBall (series z)
      (.ofScalars ℂ (fun j => (coeff A z j:ℂ))) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
    lift r to NNReal using hr.ne_top
    apply FormalMultilinearSeries.le_radius_of_summable
    simpa [smul_eq_mul,norm_mul,mul_comm,mul_left_comm,mul_assoc] using
      (converges z (q := (r:ℂ)) (by simpa using hr)).summable.norm
  · simp
  · intro q hq
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hq
    simpa [mul_comm] using converges z hq

def theta (τ : ℍ) := series z (Periodic.qParam 1 τ)

theorem holo : MDiff (theta z) := by
  intro τ
  rw [mdifferentiableAt_iff]
  have hd := (analytic_series z).differentiableOn
  rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one] at hd
  have hm := mem_ball_zero_iff.mpr (Periodic.norm_qParam_lt_one one_pos τ.im_pos)
  have he := (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hm)).comp (τ:ℂ)
    (Periodic.differentiable_qParam (h := 1) _)
  apply he.congr_of_eventuallyEq
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds τ.im_pos)] with x hx
  simp [theta,ofComplex_apply_of_im_pos hx]

theorem bounded : IsBoundedAtImInfty (theta z) :=
  isBoundedAtImInfty_of_hasSum_qExpansion (c := fun j => (coeff A z j:ℂ)) one_pos
    fun τ => converges z (Periodic.norm_qParam_lt_one one_pos τ.im_pos)

def Transforms : Prop :=
  ∀ γ ∈ ECSolve.Theta.group (level A), SlashAction.map (1:ℤ) γ (theta z) = theta z

def AtCusps : Prop :=
  ∀ c : OnePoint ℝ, IsCusp c (ECSolve.Theta.group (level A)) →
    c.IsBoundedAt (theta z) 1

theorem realize (ht : ∀ z : Label A 1, Transforms z)
    (hb : ∀ z : Label A 1, AtCusps z) : Realized A 1 := by
  intro b
  let f : Form A 1 := ⟨⟨theta b,ht b⟩,holo b,fun {c} => hb b c⟩
  refine ⟨f, fun j => ?_⟩
  exact (ModularFormClass.qExpansion_coeff_unique (f := f) (c := fun i => (coeff A b i:ℂ))
    one_pos (ECSolve.Theta.period _) (fun τ =>
      converges b (Periodic.norm_qParam_lt_one one_pos τ.im_pos)) j).symm

theorem shell_weights (m : ℕ) (ht : ∀ z : Label A 1, Transforms z)
    (hb : ∀ z : Label A 1, AtCusps z) :
    ∃ c : Fin (cutoff A (m+1)+1) → ℚ, ∀ z : Label A (m+1), ∑ j, c j * coeff A z j = 1 :=
  sharp_weights A m (realize ht hb)

end ECSolve.ShortBox.Theta
