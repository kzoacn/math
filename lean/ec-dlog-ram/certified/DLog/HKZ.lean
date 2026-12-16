/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/HKZ.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.HKZOracle

/-! # Extending basis changes to the whole space -/

noncomputable section

namespace DLog.HKZ

open DLog.Triangular DLog.Segment DLog.Realization Matrix

variable {n : ℕ}

def tailBlock (A : Mat (n + 1)) : Mat n := A.submatrix Fin.succ Fin.succ

theorem tailBlock_positive {A : Mat (n + 1)} (ha : Positive A) :
    Positive (tailBlock A) :=
  ⟨fun {_ _} hij => ha.upper (Fin.succ_lt_succ_iff.mpr hij), fun i => ha.diag i.succ⟩

section Extend

variable {R : Type} [Semiring R]

/-- The block diagonal matrix with a scalar 1 and a trailing block. -/
def extend (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  of (vecCons (vecCons 1 0) fun i => vecCons 0 (M i))

private theorem extend_one : extend (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [extend, Matrix.one_apply, eq_comm]

private theorem extend_mul (L M : Matrix (Fin n) (Fin n) R) :
    extend (L * M) = extend L * extend M := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [extend, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem extend_transpose (M : Matrix (Fin n) (Fin n) R) :
    (extend M)ᵀ = extend Mᵀ := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

end Extend

theorem extend_isUnit {M : ZMat n} (hm : IsUnit M) : IsUnit (extend M) := by
  obtain ⟨N, hn⟩ := isUnit_iff_exists_inv.mp hm
  exact isUnit_iff_exists_inv.mpr ⟨extend N, by rw [← extend_mul, hn, extend_one]⟩

theorem extend_orthogonal {U : Mat n} (hu : Uᵀ * U = 1) :
    (extend U)ᵀ * extend U = 1 := by
  rw [extend_transpose, ← extend_mul, hu, extend_one]

end DLog.HKZ
