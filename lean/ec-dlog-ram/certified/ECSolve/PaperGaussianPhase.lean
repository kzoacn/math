import ECSolve.PaperGaussianLeaf

/-! The linear phase equations require a purely imaginary period.
The quadratic phase recovery in Appendix A.4 instead uses Gram entries. -/
namespace ECSolve.Gaussian.Phase
open BinaryEC.Duplication
open scoped ComplexConjugate
variable {r : ℕ} {τ : Period r}
local notation "Point" => BinaryEC.Duplication.Lattice r

theorem real_mass (ht : PositiveImag τ) (hz : ∀ i j, (τ i j).re = 0)
    (a : Vec r) (p : Point) :
    ((T τ a 0 p).re : ℂ) = T τ a 0 p := by
  have hq (v : Vec r) : (q τ v).re = 0 := by
    simp [BinaryEC.Duplication.q,Complex.re_sum,hz]
  have hs := (normalized_abs ht a 0 p).of_norm
  apply Complex.ext
  · simp
  · rw [Complex.ofReal_im,normalized_sum,Complex.im_tsum hs]
    simp [normalizedTerm,term,dot,wave,base,Complex.exp_im,hq]

theorem equations (ht : PositiveImag τ) (hz : ∀ i j, (τ i j).re = 0)
    (a w : Vec r) (p : Point) (u v : Bits r → Point) :
    let W := fun i => weight (-dupGap τ a a p p i (u i) (v i))
    let A := exactCell τ a w p
    let X := fun i => exactCell (scale 2 τ) (plusCenter a a i) w (u i)
    let Y := fun i => exactCell (scale 2 τ) (minusCenter a a i) w (v i)
    ((A.mass^2:ℝ):ℂ) = combine W (reals X) (reals Y) ∧
    A.mass * A.phase = combine W (phases X) (phases Y) := by
  have h2 : PositiveImag (scale 2 τ) := by simpa using ht.scaled (by norm_num : (0:ℝ) < 2)
  have hz2 : ∀ i j, ((scale 2 τ) i j).re = 0 := by simp [scale,hz]
  intro W A X Y
  unfold W A reals phases X Y
  simp only [exactCell,Complex.ofReal_mul,pow_two,real_mass ht hz,
    real_mass h2 hz2]
  exact ⟨duplicate ht a 0 p u v,duplicate ht a w p u v⟩

theorem column_error {t : ℝ} (ht : 0 < t) {a b g d : ℂ}
    (hb : t ≤ ‖b‖) (ha : ‖a‖ ≤ 2 * ‖b‖)
    (hg : ‖g - a * conj b‖ ≤ t^2 / 4)
    (hd : ‖d - b‖ ≤ t / 4) :
    ‖g / conj d - a‖ ≤ t := by
  have hl : ‖b‖ - t/4 ≤ ‖d‖ := by
    have h := norm_sub_norm_le b d
    rw [norm_sub_rev] at h
    linarith
  have hn : conj d ≠ 0 := norm_pos_iff.mp (by rw [RCLike.norm_conj]; linarith)
  rw [div_sub' hn,mul_comm (conj d) a,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),RCLike.norm_conj]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (a * conj b) _).trans
  rw [← mul_sub,norm_mul,← map_sub,RCLike.norm_conj,norm_sub_rev b]
  have hm := mul_le_mul ha hd (norm_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hl ht.le]


theorem gram_recover {t : ℝ} (ht : 0 < t) (a : Bits r → ℂ) (diag : Bits r → ℝ)
    (i : Bits r) (hmax : ∀ j, diag j ≤ diag i)
    (herr : ∀ j, |diag j - ‖a j‖^2| ≤ t^2/4)
    (g : Bits r → ℂ) (d : ℂ)
    (hg : ∀ j, ‖g j - a j * conj (a i)‖ ≤ t^2 / 4)
    (hd : ‖d - a i‖ ≤ t/4) :
    ‖(if diag i ≤ 4*t^2 then 0 else (∑ j, g j) / conj d) - ∑ j, a j‖ ≤
      (2:ℝ)^r * (3*t) := by
  let x := fun j => if diag i ≤ 4*t^2 then (0:ℂ) else g j / conj d
  have hx (j) : ‖x j - a j‖ ≤ 3*t := by
    have hu := (abs_le.mp (herr j)).1
    have hl := (abs_le.mp (herr i)).2
    unfold x
    split
    next h =>
      rw [zero_sub,norm_neg]
      nlinarith [hmax j,norm_nonneg (a j)]
    next h =>
      have hi : t ≤ ‖a i‖ := by nlinarith [norm_nonneg (a i)]
      have hj : ‖a j‖ ≤ 2 * ‖a i‖ := by nlinarith [hmax j,norm_nonneg (a j)]
      exact (column_error ht hi hj (hg j) hd).trans (by linarith)
  have eq : (if diag i ≤ 4*t^2 then 0 else (∑ j, g j) / conj d) = ∑ j, x j := by
    split <;> rename_i h <;> simp [x,h,div_eq_mul_inv,Finset.sum_mul]
  rw [eq,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hx j).trans ?_)
  simp [Bits]

end ECSolve.Gaussian.Phase
