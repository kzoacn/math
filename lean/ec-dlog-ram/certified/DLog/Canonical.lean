/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/Canonical.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.Realization

/-! # Basis and orthonormal frame changes -/

noncomputable section

namespace DLog.Canonical

open Matrix DLog.Realization DLog.Triangular DLog.Segment

variable {n m : ℕ}

/-- A concrete change of integer basis and orthonormal frame. -/
structure Change (n : ℕ) where
  M : ZMat n
  U : Mat n
  unit : IsUnit M
  orth : Uᵀ * U = 1

namespace Change

def act (T : Change n) (A : Mat n) : Mat n := T.U * (A * castMat T.M)

end Change

end DLog.Canonical
