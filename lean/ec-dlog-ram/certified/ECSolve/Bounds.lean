import ECSolve.HeightControl
import ECSolve.ExpandEdge

/-!
# Sizes of the simultaneous reconstruction problem

Both products in the uniqueness argument have degree at most twice the
budget of the individual numerator or denominator. We use the same list of
field elements for the nodal parameters and the interpolation scan.
-/

namespace ECSolve.Bounds

def precision (B d : ℕ) := 2 * Degree.order B d (Degree.netBudget B d)
def poolSize (B d : ℕ) := max (Expand.edgeScan B d (precision B d)) (2*(3*d-1)+4)

theorem sufficient_scan (B d : ℕ) : Expand.edgeScan B d (precision B d) ≤ poolSize B d :=
  le_max_left _ _

theorem sufficient_seeds (B d : ℕ) : 2*(3*d-1)+4 ≤ poolSize B d := le_max_right _ _

end ECSolve.Bounds
