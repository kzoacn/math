import ECSolve.PaperFrequency

/-! # Error and absolute convergence of the lattice reduction in (6.5) -/

noncomputable section
namespace ECSolve.Damping
open Finset Real

variable {h : ℕ} (a : Fin h → Axis) (τ : ℝ) {A : ℝ}

theorem inside (x : Fin h → ℕ) (hx : ∀ i, x i < (a i).width) :
    approx a τ x = value a x :=
  prod_congr rfl fun i _ => (a i).exact_inside h τ (hx i)

theorem outside (x : Fin h → ℕ) (hx : ¬∀ i, x i < (a i).width) :
    value a x = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp hx
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem escaped (x : Fin h → ℕ) (hx : ¬∀ i, x i < (a i).width)
    (hne : approx a τ x ≠ 0) : 8 * (h:ℝ) ≤ energy a x := by
  obtain ⟨i,hi⟩ := not_forall.mp hx
  have hi' := (a i).tail h τ (le_of_not_gt hi) (prod_ne_zero_iff.mp hne i (mem_univ i))
  exact hi'.trans (single_le_sum (f := fun j => (a j).ratio (x j))
    (fun j _ => (a j).ratio_nonneg _) (mem_univ i))

def loss (h : ℕ) (τ A : ℝ) := A^h * Real.exp (-3*τ*h)

theorem pointwise (ht : 0 ≤ τ) (ha : 0 ≤ A)
    (hw : ∀ i, ∀ j < (a i).width, ‖(a i).weight j‖ ≤ A) (x : Fin h → ℕ) :
    ‖approx a τ x - value a x‖ ≤ Real.exp (-τ/2 * energy a x) * loss h τ A := by
  have hp : 0 ≤ loss h τ A := by unfold loss; positivity
  by_cases hx : ∀ i, x i < (a i).width
  · rw [inside a τ x hx, sub_self, norm_zero]; positivity
  rw [outside a x hx, sub_zero]
  by_cases hz : approx a τ x = 0
  · rw [hz, norm_zero]; positivity
  have hl := escaped a τ x hx hz
  rw [factorization, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_prod]
  refine (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => (a i).table_norm h τ ha ht (hw i) _)) (Real.exp_pos _).le).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← Real.exp_natCast_mul, loss,
    mul_left_comm, ← Real.exp_add, mul_left_comm (Real.exp _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hl ht])

variable {Z : Type*} (J : Z → Fin h → ℕ) (u : Z → ℂ)

def mass (z : Z) := ‖u z‖ * Real.exp (-τ/2 * energy a (J z))
def integrand (b : Frequency a) (z : Z) :=
  u z * ((Real.exp (-τ * energy a (J z)) : ℂ) * phase a b (J z))
def response (b : Frequency a) := ∑' z, integrand a τ J u b z
def transform := ∑ b : Frequency a, weight a τ b * response a τ J u b
def exactSum := ∑' z, u z * value a (J z)

theorem integrand_bound (ht : 0 ≤ τ) (b : Frequency a) (z : Z) :
    ‖integrand a τ J u b z‖ ≤ mass a τ J u z := by
  rw [integrand, mass, norm_mul, norm_mul, phase_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg a _))) (norm_nonneg _)

theorem transform_eq (ht : 0 ≤ τ) (hs : Summable (mass a τ J u)) :
    transform a τ J u = ∑' z, u z * approx a τ (J z) := by
  have summ (b : Frequency a) := Summable.of_norm_bounded hs (integrand_bound a τ J u ht b)
  unfold transform response
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun b _ => (summ b).mul_left (weight a τ b))]
  apply tsum_congr
  intro z
  rw [expansion, Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  rw [integrand, mul_left_comm]

theorem error_bound (ht : 0 ≤ τ) (ha : 0 ≤ A)
    (hw : ∀ i, ∀ j < (a i).width, ‖(a i).weight j‖ ≤ A)
    (hs : Summable (mass a τ J u)) :
    ‖transform a τ J u - exactSum a J u‖ ≤ (∑' z, mass a τ J u z) * loss h τ A := by
  let f := fun z => u z * approx a τ (J z)
  let g := fun z => u z * value a (J z)
  have hf : Summable f := by
    have hi (b : Frequency a) := Summable.of_norm_bounded hs (integrand_bound a τ J u ht b)
    refine (summable_sum (s := univ) (fun b _ => (hi b).mul_left (weight a τ b))).congr ?_
    intro z
    unfold f
    rw [expansion, Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    rw [integrand, mul_left_comm]
  have hb (z : Z) : ‖f z - g z‖ ≤ mass a τ J u z * loss h τ A := by
    unfold f g mass
    rw [← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (pointwise a τ ht ha hw _) (norm_nonneg _)
  have hmaj := hs.mul_right (loss h τ A)
  have he : Summable (fun z => f z - g z) := Summable.of_norm_bounded hmaj hb
  have hg : Summable g := by simpa [Function.comp_def] using hf.sub he
  rw [transform_eq a τ J u ht hs]
  change ‖(∑' z, f z) - ∑' z, g z‖ ≤ _
  rw [← hf.tsum_sub hg, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm he.norm).trans (Summable.tsum_le_tsum hb he.norm hmaj)

end ECSolve.Damping
