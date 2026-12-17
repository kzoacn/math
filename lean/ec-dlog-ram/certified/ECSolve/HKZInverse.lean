import DLog.FastInverse
import Mathlib.Data.Int.Order.Units

/-!
# Executable inverses of integer basis changes

Use rational elimination for the determinant and signed minors.
A unit in the integers is its own inverse.
-/

namespace ECSolve.HKZ

open DLog.FastMatrix (tabulate integerDet integerAdjugate)

variable {r : ℕ}

/-- Integer determinant times the adjugate, tabulated once for subsequent lookups.
This gives an inverse whenever the change of basis is unimodular. -/
def inverse (M : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  let A := tabulate M
  tabulate (integerDet A • integerAdjugate A)

theorem inverse_eq (M : Matrix (Fin r) (Fin r) ℤ) (hu : IsUnit M.det) :
    inverse M = M⁻¹ := by
  rw [inverse, DLog.FastMatrix.tabulate_eq, DLog.FastMatrix.tabulate_eq,
    DLog.FastMatrix.integerDet_eq, DLog.FastMatrix.integerAdjugate_eq,
    Matrix.nonsing_inv_apply M hu, Int.units_inv_eq_self, IsUnit.unit_spec]

end ECSolve.HKZ
