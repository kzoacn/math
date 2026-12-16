import Mathlib.Analysis.Real.Pi.Bounds
import ECSolve.PaperThetaSeries

/-! A uniform bound on the binary theta series as the imaginary part
approaches zero, via cumulative shell counts and a geometric series. -/
noncomputable section
namespace ECSolve.ShortBox.Theta
open Finset UpperHalfPlane Function
variable {A : ℕ} (z : Label A 1)

theorem disk (n : ℕ) : (fiber A n z).card ≤ 9*(n+1) := by
  let I := Icc (-(n.sqrt:ℤ)) (n.sqrt:ℤ)
  have aux (x : ℤ) (hx : x^2 ≤ n) : x ∈ I := by
    have h : x.natAbs ≤ n.sqrt := Nat.le_sqrt.mpr (by
      rw [← sq]
      exact_mod_cast (show (x.natAbs:ℤ)^2 ≤ n by rw [Int.natAbs_sq]; exact hx))
    unfold I; rw [mem_Icc]
    omega
  have he : (fiber A n z).card ≤ (I ×ˢ I).card := by
    apply card_le_card_of_injOn (fun u => (u.1 0,u.2 0))
    · intro u hu
      have h := (mem_ball n u).mp (mem_filter.mp hu).1
      simp [normSq] at h
      exact mem_product.mpr ⟨aux _ (by nlinarith [sq_nonneg (u.2 0)]),
        aux _ (by nlinarith [sq_nonneg (u.1 0)])⟩
    · intro u _ v _ h
      apply Prod.ext <;> funext i <;> rw [Subsingleton.elim i 0]
      · exact (Prod.mk.inj h).1
      · exact (Prod.mk.inj h).2
  refine he.trans ?_
  rw [card_product,show I.card = 2*n.sqrt+1 by unfold I; rw [Int.card_Icc]; omega]
  nlinarith [Nat.sqrt_le n, Nat.sqrt_le_self n]

theorem partial_bound (n : ℕ) :
    ∑ i ∈ range (n+1), ((slice z i).card:ℝ) ≤ 9*((n:ℝ)+1) := by
  rw [← Fin.sum_univ_eq_sum_range]
  have e := cumulative A n z
  change ∑ i : Fin (n+1), ((slice z i).card:ℚ) = _ at e
  have he : ∑ i : Fin (n+1), (slice z i).card = (fiber A n z).card := by exact_mod_cast e
  exact_mod_cast he.le.trans (disk z n)


theorem geometric_bound {q : ℂ} (hq : ‖q‖ < 1) :
    ‖series z q‖ ≤ 9 * (1-‖q‖)⁻¹ := by
  let r := ‖q‖
  let a := fun i => ((slice z i).card:ℝ)
  have hr : 0 ≤ r := norm_nonneg _
  have hg := hasSum_geometric_of_lt_one hr hq
  have ha : Summable (fun i => a i * r^i) := by
    have h := (converges z hq).summable.norm
    change Summable (fun i => ‖(((slice z i).card:ℚ):ℂ) • q^i‖) at h
    simpa [smul_eq_mul,norm_mul,a,r] using h
  have hconv := ha.mul_of_nonneg hg.summable (fun i => by
    change 0 ≤ a i * r^i
    unfold a
    positivity) (fun i => pow_nonneg hr i)
  have hg2 := hg.summable.mul_of_nonneg hg.summable (fun i => pow_nonneg hr i)
    (fun i => pow_nonneg hr i)
  have hp : 0 < (1-r)⁻¹ := inv_pos.mpr (sub_pos.mpr hq)
  have he : ‖series z q‖ ≤ ∑' i, a i*r^i := by
    have h := (converges z hq).norm_le_of_bounded ha.hasSum
    apply h
    intro i
    change ‖(((slice z i).card:ℚ):ℂ) • q^i‖ ≤ _
    simp [a,r]
  refine he.trans (le_of_mul_le_mul_right ?_ hp)
  rw [← hg.tsum_eq,ha.tsum_mul_tsum_eq_tsum_sum_range hg.summable hconv]
  rw [mul_assoc,hg.summable.tsum_mul_tsum_eq_tsum_sum_range hg.summable hg2,
    ← tsum_mul_left]
  have h1 := summable_sum_mul_range_of_summable_mul (f := fun i => a i*r^i)
    (g := fun i => r^i) hconv
  have h2 := summable_sum_mul_range_of_summable_mul (f := fun i => r^i)
    (g := fun i => r^i) hg2
  refine h1.tsum_le_tsum ?_ (h2.mul_left 9)
  intro n
  have hh (i) (hi : i ∈ range (n+1)) : r^i * r^(n-i) = r^n := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  have eq : (∑ i ∈ range (n+1), a i * r^i * r^(n-i)) =
      (∑ i ∈ range (n+1), a i) * r^n := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [mul_assoc,hh i hi]
  rw [eq, sum_congr (s₁ := range (n+1)) rfl hh,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (partial_bound z n) (pow_nonneg hr _)

theorem growth (τ : ℍ) : ‖theta z τ‖ ≤ 9 * (1 + τ.im⁻¹) := by
  refine (geometric_bound z (Periodic.norm_qParam_lt_one one_pos τ.im_pos)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Periodic.norm_qParam,coe_im,div_one,show -2*Real.pi*τ.im = -(2*Real.pi*τ.im) by ring,
    Real.exp_neg]
  have ht := τ.im_pos
  have he : 1 + τ.im ≤ Real.exp (2*Real.pi*τ.im) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [Real.pi_gt_three]
  have h : (Real.exp (2*Real.pi*τ.im))⁻¹ ≤ (1+τ.im)⁻¹ :=
    inv_anti₀ (by positivity) he
  calc
    _ ≤ (1-(1+τ.im)⁻¹)⁻¹ := by
      apply inv_anti₀ _ (sub_le_sub_left h _)
      exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
    _ = _ := by
      rw [show 1-(1+τ.im)⁻¹ = τ.im/(1+τ.im) by field_simp; ring, inv_div]
      field_simp
      ring

end ECSolve.ShortBox.Theta
