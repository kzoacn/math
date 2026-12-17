/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/KannanUnit.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.Kannan

/-! # Unimodular extensions to a prefix and a suffix -/

namespace DLog.Kannan

open Matrix

open DLog.Realization (ZMat)

variable {n : ℕ}

theorem onTail_unit {M : ZMat n} (h : IsUnit M) : IsUnit (onTail M) := by
  have hz (i : Fin (n+1)) (hi : i ≠ 0) : onTail M i 0 = 0 := by
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => rfl
  have hs : (onTail M).submatrix Fin.succ Fin.succ = M := by ext i j; rfl
  rw [isUnit_iff_isUnit_det, Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · rw [Fin.succAbove_zero, hs]
    simpa [onTail] using (isUnit_iff_isUnit_det _).mp h
  · intro i _ hi
    rw [hz i hi, mul_zero, zero_mul]
  · simp

theorem onPrefix_unit {k n : ℕ} {M : ZMat k} (h : IsUnit M) (hn : k ≤ n) :
    IsUnit (GramMatrix.onPrefix n M) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [GramMatrix.onPrefix_eq]
  exact Realization.extend_unit h _

end DLog.Kannan
