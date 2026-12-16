import ECSolve.PaperDampingProduct

namespace ECSolve.Damping
open Gaussian.Gram Finset Real
variable {h : ℕ} (v : Fin h → Axis) (a : Fin h → ℕ → ℚ)

def aggregateBits (p b r : ℕ) :=
  p + 4 + Nat.clog 2 (Fintype.card (Frequency v)) +
    (b + weightBits v (precision h p b r) r)

def aggregate (p b r : ℕ) (s : Frequency v → ℚ × ℚ) :=
  ∑ i, times (rationalWeight v a (precision h p b r) r (aggregateBits v p b r) i) (s i)

theorem product_budget (p b c N : ℕ) :
    let e := 1/(2:ℝ)^(p+4+Nat.clog 2 N+(b+c))
    (N:ℝ)*(e*2^b + e*2^c + e^2) ≤ 1/(2:ℝ)^(p+2) := by
  intro e
  have he : e ≤ 1 := one_div_le_one_div_of_le (by norm_num)
    (one_le_pow₀ (by norm_num)) |>.trans_eq (by norm_num)
  have hz : 0 ≤ e := by unfold e; positivity
  have h₁ : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  have h₂ : 1 ≤ (2:ℝ)^c := one_le_pow₀ (by norm_num)
  have h₃ : e*2^b + e*2^c + e^2 ≤ e*(4*2^(b+c)) := by
    rw [pow_add]
    have ht : (2:ℝ)^b + 2^c + e ≤ 4*(2^b*2^c) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ht hz]
  have hn : (N:ℝ) ≤ 2^Nat.clog 2 N := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N
  apply (mul_le_mul hn h₃ (by positivity) (by positivity)).trans
  unfold e
  rw [pow_add (2:ℝ) (p+4+_),pow_add (2:ℝ) (p+4),pow_add (2:ℝ) p 4,pow_add (2:ℝ) p 2]
  exact le_of_eq (by field_simp; ring)

variable {Z : Type*} (J : Z → Fin h → ℕ) (u : Z → ℂ) {p b r : ℕ}

theorem aggregate_error (hh : 0 < h)
    (ha : ∀ i j, j < (v i).width → (a i j:ℂ) = (v i).weight j)
    (hr : ∀ i j, j < (v i).width → ‖(v i).weight j‖ ≤ (2:ℝ)^r)
    (hs : Summable (mass v π J u)) (hb : ∑' z, mass v π J u z ≤ 2^b)
    (s : Frequency v → ℚ × ℚ)
    (he : ∀ i, ‖toC (s i) - response v (damping h p b r) J u i‖ ≤
      1/(2:ℝ)^aggregateBits v p b r) :
    ‖toC (aggregate v a p b r s) - exactSum v J u‖ ≤ 1/(2:ℝ)^(p+1) := by
  let t := damping h p b r
  have hp : π ≤ t := le_mul_of_one_le_right pi_pos.le
    (by exact_mod_cast (by unfold precision; omega : 1 ≤ precision h p b r))
  have ht := pi_pos.le.trans hp
  have hm : ∑ i, ‖weight v t i‖ ≤ 2^weightBits v (precision h p b r) r :=
    (weight_mass v (by positivity) ht hr).trans (weightBound_le v _ r)
  have hu (i) : ‖response v t J u i‖ ≤ 2^b := by
    have hle (z) : ‖integrand v t J u i z‖ ≤ mass v π J u z := by
      refine (integrand_bound v t J u ht i z).trans ?_
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg v _))
    have hh' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs
    exact (norm_tsum_le_tsum_norm hh').trans ((hh'.tsum_le_tsum hle hs).trans hb)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (transform v t J u) _).trans ?_
  have hw : ‖toC (aggregate v a p b r s) - transform v t J u‖ ≤ 1/(2:ℝ)^(p+2) := by
    rw [aggregate,toC_sum,transform,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    refine le_trans ?_ (product_budget p b (weightBits v (precision h p b r) r)
      (Fintype.card (Frequency v)))
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i _ => ?_
    rw [times_eq]
    exact ECIdentity.Fourier.product_error
      ((single_le_sum (fun j _ => norm_nonneg (weight v t j)) (mem_univ i)).trans hm)
      (hu i) (weight_error v a ha hr _ _ i) (he i)
  apply (add_le_add hw (dyadic_error v J u hh p b r hr hs hb)).trans
  rw [pow_add,pow_add,pow_add]
  field_simp
  norm_num
end ECSolve.Damping
