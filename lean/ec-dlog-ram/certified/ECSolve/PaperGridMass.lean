import ECSolve.PaperGridDamping

noncomputable section
namespace ECSolve.ShortBox.Lifted.Grid
open Finset Damping Real

theorem series (t : ℝ) (ht : 1 ≤ t) (S : Finset ℕ) :
    ∑ i ∈ S, exp (-(i:ℝ)/t) ≤ t+1 := by
  have hp : 0 < t := by linarith
  let r := exp (-1/t)
  have hr : 0 < r := exp_pos _
  have hl : r < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hp)
  have h₀ (i : ℕ) : exp (-(i:ℝ)/t) = r^i := by
    rw [show -(i:ℝ)/t = i*(-1/t) by ring,exp_natCast_mul]
  simp_rw [h₀]
  apply ((summable_geometric_of_lt_one hr.le hl).sum_le_tsum S
    (fun _ _ => by positivity)).trans
  rw [tsum_geometric_of_lt_one hr.le hl,inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-r)]
  have he : (t+1)*r ≤ t := by
    unfold r
    rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (1/t)) hp.le
    rw [mul_add,mul_one,mul_one_div,div_self hp.ne'] at h
    linarith
  nlinarith

theorem line (t : ℝ) (ht : 1 ≤ t) (S : Finset ℤ) :
    ∑ i ∈ S, exp (-((i:ℝ)^2)/t) ≤ 2*(t+1) := by
  have half (T : Finset ℤ) (hi : Set.InjOn Int.natAbs T) :
      ∑ i ∈ T, exp (-((i:ℝ)^2)/t) ≤ t+1 := by
    apply le_trans _ (series t ht (T.image Int.natAbs))
    rw [sum_image hi]
    refine sum_le_sum fun i _ => exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg ?_) (by linarith))
    have h : (i.natAbs:ℤ) ≤ i^2 := by
      rcases le_or_gt 0 i with h|h
      · rw [Int.natAbs_of_nonneg h]
        nlinarith [show i = 0 ∨ 1 ≤ i by omega]
      · rw [show (i.natAbs:ℤ) = -i by omega]
        nlinarith [show i ≤ -1 by omega]
    simpa only [Int.cast_natCast,Int.cast_pow] using (Int.cast_le (R := ℝ)).mpr h
  rw [← sum_filter_add_sum_filter_not S (fun i => 0 ≤ i),two_mul]
  apply add_le_add <;> apply half <;> intro x hx y hy he <;>
    simp only [mem_coe,mem_filter] at hx hy <;> omega

theorem lattice {Z σ : Type*} [Fintype σ] (v : Z → σ → ℤ) (hv : Function.Injective v)
    (t : ℝ) (ht : 1 ≤ t) (S : Finset Z) :
    ∑ x ∈ S, exp (-(∑ i, (v x i:ℝ)^2)/t) ≤ (2*(t+1))^Fintype.card σ := by
  classical
  let T := fun i => S.image (fun x => v x i)
  let f := fun x : σ → ℤ => ∏ i, exp (-((x i:ℝ)^2)/t)
  have hs : S.image v ⊆ Fintype.piFinset T := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact Fintype.mem_piFinset.mpr fun i => mem_image.mpr ⟨y,hy,rfl⟩
  trans ∑ x ∈ S.image v, f x
  · rw [sum_image hv.injOn]
    refine le_of_eq (sum_congr rfl fun x _ => ?_)
    simp [f,← exp_sum,← sum_div]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold f; positivity)).trans ?_
  unfold f
  rw [← prod_univ_sum T (fun _ i => exp (-((i:ℝ)^2)/t))]
  simpa using prod_le_prod₀ (s := (univ : Finset σ))
    (fun i _ => sum_nonneg fun _ _ => (exp_pos _).le) (fun i _ => line t ht (T i))

variable {m A g : ℕ} (l : Weights A m) (V : ℕ)

theorem flat_square (x : Point m g) :
    ∑ i, (flat x i:ℝ)^2 = ∑ j, (norms x j:ℝ) := by
  have h (j : Fin g) : 0 ≤ normSq (x.1 j) := by
    unfold normSq
    exact sum_nonneg fun _ _ => by positivity
  have ht : 0 ≤ ∑ i, (x.2 i)^2 := sum_nonneg fun _ _ => by positivity
  have hc (a : ℤ) (ha : 0 ≤ a) : (a.toNat:ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg ha
  rw [Fin.sum_univ_succ]
  simp only [norms,Fin.cons_zero,Fin.cons_succ,hc _ ht,hc _ (h _)]
  simp [Axis,Fintype.sum_sum_type,Fintype.sum_prod_type,flat,normSq,sum_add_distrib,
    add_comm]

def scale (A m V : ℕ) := V + cutoff A m + 1

theorem energy_lower (x : Point m g) :
    (∑ i, (flat x i:ℝ)^2) / scale A m V ≤ energy (axes l V g) (norms x) := by
  rw [flat_square,sum_div]
  refine sum_le_sum fun i _ => ?_
  have hh : (axes l V g i).width ≤ scale A m V := by
    cases i using Fin.cases <;> simp [axes,scale]
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (axes l V g i).positive)
    (by exact_mod_cast hh)

def massBits (A m V g : ℕ) := Nat.clog 2 (2*(scale A m V+1)) * ((2*g+1)*m)

theorem mass_bound (u : Point m g → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) :
    Summable (Damping.mass (axes l V g) π norms u) ∧
    ∑' x, Damping.mass (axes l V g) π norms u x ≤ 2^massBits A m V g := by
  have hs : 1 ≤ (scale A m V:ℝ) := by exact_mod_cast (by unfold scale; omega : 1 ≤ scale A m V)
  have hp (S : Finset (Point m g)) :
      ∑ x ∈ S, Damping.mass (axes l V g) π norms u x ≤ 2^massBits A m V g := by
    refine le_trans (b := ∑ x ∈ S, exp (-(∑ i, (flat x i:ℝ)^2)/scale A m V)) ?_
      ((lattice flat flat_inj _ hs S).trans ?_)
    · refine sum_le_sum fun x _ => (mul_le_of_le_one_left (exp_pos _).le (hu x)).trans ?_
      rw [neg_div,neg_div]
      apply exp_le_exp.mpr
      have h := energy_lower l V x
      nlinarith [energy_nonneg (axes l V g) (norms x),pi_gt_three]
    · rw [dimension,massBits,pow_mul (2:ℝ)]
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2*(scale A m V+1))
  have hn : 0 ≤ Damping.mass (axes l V g) π norms u :=
    fun _ => mul_nonneg (norm_nonneg _) (exp_pos _).le
  exact ⟨summable_of_sum_le hn hp,Real.tsum_le_of_sum_le hn hp⟩

end ECSolve.ShortBox.Lifted.Grid
