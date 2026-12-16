/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/HKZConfirmation.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.ReductionSpec

/-! # Zero- and one-dimensional reductions -/

namespace DLog.ReductionSpec

open Matrix DLog.Triangular DLog.Segment DLog.SizeReduction
open DLog.RationalGeometry (QMat castMatrix)
open DLog.GramMatrix (Valid)

variable {n : ℕ}

private theorem valid_triangular {G : QMat n} (h : Valid G) :
    ∃ R : Mat n, Positive R ∧ castMatrix G = Rᵀ * R := by
  obtain ⟨F, hf, hg⟩ := h
  obtain ⟨U, hu, hp⟩ := triangularize hf
  exact ⟨U * F, hp, by rw [hg, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
    hu, Matrix.one_mul]⟩

theorem reduced_zero {G : QMat 0} (h : Valid G) : Reduced G := by
  obtain ⟨R, hp, hg⟩ := valid_triangular h
  refine ⟨R, hp, hg, ?_, fun {i} => Fin.elim0 i⟩
  intro k d e i
  omega

theorem reduced_one {G : QMat 1} (h : Valid G) : Reduced G := by
  obtain ⟨R, hp, hg⟩ := valid_triangular h
  refine ⟨R, hp, hg, ?_, fun {i j} hij => (not_lt_of_ge (Subsingleton.elim j i).le hij).elim⟩
  intro k d e i hi
  have hd : d = 1 := by omega
  subst d
  have hk : k = 0 := by omega
  subst k
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change MinLength R (R 0 0)
  intro z hz
  have hz0 : z 0 ≠ 0 := by
    intro he
    apply hz
    funext j
    rw [Subsingleton.elim j 0]
    exact he
  have hle : 1 ≤ |(z 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
  have hsq := one_le_pow₀ (n := 2) hle
  rw [sq_abs] at hsq
  simp only [Fin.sum_univ_one, point, mulVec, dotProduct, mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) hsq

end DLog.ReductionSpec
