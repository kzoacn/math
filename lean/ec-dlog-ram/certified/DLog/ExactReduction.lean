/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/ExactReduction.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.KannanUnit

/-! # A shortest primitive column and the projected Gram matrix -/

namespace DLog.ExactReduction

open Matrix DLog.Triangular DLog.Realization DLog.Segment
open DLog.RationalGeometry (QMat castMatrix)
open DLog.GramMatrix (change Valid)

variable {n : ℕ}

/-- Install an explicit shortest primitive column. -/
@[macro_inline] def firstMatrix (G : QMat (n+1)) : ZMat (n+1) :=
  PrimitiveColumn.extend (GramShortest.search G)

theorem first_unit (G : QMat (n+1)) : IsUnit (firstMatrix G) :=
  PrimitiveColumn.extend_unit _

theorem first_column {G : QMat (n+1)} (hg : Valid G) :
    (firstMatrix G).col 0 = GramShortest.search G :=
  PrimitiveColumn.extend_col_zero (GramShortest.search_primitive hg (Nat.succ_pos n))

theorem onTail_eq (M : ZMat n) : Kannan.onTail M = HKZ.extend M := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

/-- The rational computation is independent of any rotation used to
describe a real basis. -/
theorem project_gram {G : QMat (n+1)} {R : Mat (n+1)} (hr : Positive R)
    (hg : castMatrix G = Rᵀ * R) :
    castMatrix (Kannan.project G) = (HKZ.tailBlock R)ᵀ * HKZ.tailBlock R := by
  simpa only [Kannan.project, FastMatrix.tabulate_eq, HKZ.tailBlock] using
    RationalLLL.project_gram hr hg

end DLog.ExactReduction
