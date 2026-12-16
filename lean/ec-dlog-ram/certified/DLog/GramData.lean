/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/GramData.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.RationalGeometry

/-! # Leading principal blocks of Gram matrices -/

namespace DLog.GramData

open Matrix Triangular RationalGeometry

variable {n k l : ℕ}

/-- Leading principal block. The zero fallback makes the function total
on requests outside the available rank. -/
def leading (G : QMat n) (k : ℕ) : QMat k :=
  if hk : k ≤ n then G.submatrix (Fin.castLE hk) (Fin.castLE hk) else 0

theorem leading_eq (G : QMat (k + l)) {R : Mat (k + l)}
    (hr : Positive R) (hg : castMatrix G = Rᵀ * R) :
    castMatrix (leading G k) = (front k l R)ᵀ * front k l R := by
  rw [leading, dif_pos (Nat.le_add_right k l)]
  change front k l (castMatrix G) = _
  rw [hg]
  have h := gram_front (n := k) (m := l) (U := 1) (F := R) (by simp) (by simpa using hr)
  simpa only [prefixGram, Matrix.one_mul] using h

end DLog.GramData
