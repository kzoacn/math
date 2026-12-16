/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/HKZOracle.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.Segment

/-! # Integer basis changes in real coordinates -/

namespace DLog.Realization

open Matrix DLog.Triangular DLog.Segment

abbrev ZMat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def castMat {n : ℕ} (M : ZMat n) : Mat n := M.map (Int.castRingHom ℝ)

end DLog.Realization
