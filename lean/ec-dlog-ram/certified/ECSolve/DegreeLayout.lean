import ECSolve.DegreeBoxes
import ECSolve.QuotientLinearOrder

/-!
# Encoding order for recovery on digit columns
-/

namespace ECSolve.Degree

open ECIdentity.Digits

scoped instance colLayoutOrder (d : ℕ) : QuotientLinear.LayoutOrder (Col d) :=
  ⟨Columns.indices d, colLayout d⟩

end ECSolve.Degree
