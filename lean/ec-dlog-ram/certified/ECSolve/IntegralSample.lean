import ECSolve.IntegralHeight

/-!
# Rational sample points from the existing integer sample estimates

Polarization at step one supplies a simultaneous denominator for all
quadratic coefficients. Evaluating on the new grid multiplies this
denominator by at most the square of the grid spacing denominator.
-/

namespace ECSolve.Integral

open Finset Matrix BinaryEC BinaryEC.Moment BinaryEC.ThetaBox BinaryEC.ThetaPoisson

variable {D d P H : ℕ}

theorem node_grid (i : Fin (D+1)) : Grid (D+1) (node i : ℝ) := by
  rw [node, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  simpa only [Int.cast_natCast] using Grid.divide (i.val : ℤ) (Nat.succ_pos D)

theorem node_mem (i : Fin (D+1)) : (node i : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
  rw [node, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast i.isLt)⟩

theorem node_size (i : Fin (D+1)) : FractionBits (node i) (D+1) := by
  have hb : |(node i : ℝ)| ≤ (2 : ℝ)^0 := by
    rw [pow_zero, abs_of_nonneg (node_mem i).1]
    exact (node_mem i).2.le
  exact (node_grid i).fraction (H := D+1) (S := 0) (Nat.succ_pos D) Nat.lt_two_pow_self.le hb rfl

theorem point_mem {α : Type*} (v : α → Fin (D+1)) :
    (fun i => (point v i : ℝ)) ∈ Set.Icc (0 : α → ℝ) 1 :=
  ⟨fun i => (node_mem (v i)).1, fun i => (node_mem (v i)).2.le⟩

theorem grid_sum {α : Type*} [Fintype α] {f : α → ℂ}
    (hf : ∀ i, ComplexGrid d (f i)) : ComplexGrid d (∑ i, f i) := by
  rw [ComplexGrid, Complex.re_sum, Complex.im_sum]
  exact ⟨Grid.sum (fun i => (hf i).1), Grid.sum (fun i => (hf i).2)⟩

theorem grid_scale_right {z : ℂ} {t : ℝ} {m : ℕ}
    (hz : ComplexGrid d z) (ht : Grid m t) : ComplexGrid (m*d) (z * (t : ℂ)) := by
  rw [mul_comm z]
  exact hz.scale ht

/-- A common denominator after evaluating the quadratic on the new grid. -/
def sampleDen (D d : ℕ) := (D+1)*((D+1)*(2*d))

def sampleDenBits (D H : ℕ) := (D+1)+((D+1)+(1+H))

def sampleBits (D P H : ℕ) := sampleDenBits D H + (15+P)

theorem sample_denom (D : ℕ) (hd : Denom d H) :
    Denom (sampleDen D d) (sampleDenBits D H) := by
  have hn := Denom.nat (D+1) (Nat.succ_pos _)
  have ht : Denom 2 1 := ⟨by decide, by decide⟩
  exact hn.mul (hn.mul (ht.mul hd))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Input ι → ℂ} {f : (ι × Bool → ℚ) → Pair}

theorem sample_grid (hF : GaussianQuadratic F)
    (hg : ∀ x, Sample x → ComplexGrid d (F x)) (v : ι × Bool → Fin (D+1)) :
    ComplexGrid (sampleDen D d) (F (fun i => (point v i : ℝ))) := by
  obtain ⟨Q,u,c,hs,he⟩ := hF.isForm
  have hr : Represents F (Q.map embed) (embed ∘ u) (embed c) :=
    ⟨map_symmetric embed Q hs, he⟩
  obtain ⟨hm,hb,hc⟩ := polarized_grid hr hg
  let x := fun i => (point v i : ℝ)
  have hx (i) : Grid (D+1) (x i) := node_grid (v i)
  rw [hr.value]
  change ComplexGrid (sampleDen D d)
    ((∑ i, (x i : ℂ) * ∑ j, (Q.map embed) i j * (x j : ℂ)) +
      (∑ i, (embed ∘ u) i * (x i : ℂ)) + embed c)
  refine ((grid_sum fun i => ?_).add ((grid_sum fun i =>
    grid_scale_right (hb i) (hx i)).enlarge (dvd_mul_left _ _))).add
      (hc.enlarge (dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _)))
  exact (grid_sum fun j => grid_scale_right (hm i j) (hx j)).scale (hx i)

/-- A uniform height bound for every call to the rational exponent. -/
theorem sample_height
    (hf : ∀ x, embed (embedPair (f x)) = F (fun i => (x i : ℝ)))
    (hF : GaussianQuadratic F) (hg : ∀ x, Sample x → ComplexGrid d (F x))
    (hb : ∀ x ∈ Set.Icc (0 : Input ι) 1, ‖F x‖ ≤ 20000*(P : ℝ))
    (v : ι × Bool → Fin (D+1)) :
    Height (sampleDen D d) (15+P) (embed (embedPair (f (point v)))) := by
  rw [hf]
  have hn : Fits 20000 15 := by constructor <;> norm_num
  exact ⟨(sample_grid hF hg v).integral, (hb _ (point_mem v)).trans
    (hn.mul (Fits.nat P)).2⟩

theorem sample_size
    (hf : ∀ x, embed (embedPair (f x)) = F (fun i => (x i : ℝ)))
    (hF : GaussianQuadratic F) (hd : 0 < d) (hD : d ≤ 2^H)
    (hg : ∀ x, Sample x → ComplexGrid d (F x))
    (hb : ∀ x ∈ Set.Icc (0 : Input ι) 1, ‖F x‖ ≤ 20000*(P : ℝ))
    (v : ι × Bool → Fin (D+1)) :
    PairBits (f (point v)) (sampleBits D P H) :=
  (sample_height hf hF hg hb v).pair (sample_denom D ⟨hd,hD⟩)

end ECSolve.Integral
