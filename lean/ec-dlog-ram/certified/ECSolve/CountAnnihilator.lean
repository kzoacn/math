import ECSolve.CountRecover
import ECSolve.PrimaryInput

/-!
# The annihilator on the explicit curve input

The same integer works simultaneously for the two given points and for
all the remaining rational points of the curve.
-/

namespace ECSolve.Count

open Primary

def annihilator (D : CurveInput) : ℕ := recover D.W D.q

theorem annihilator_spec (D : CurveInput) :
    0 < annihilator D ∧ annihilator D ≤ 2*(D.q+1) ∧
      ∀ P : D.W.Point, annihilator D • P = 0 := by
  have h := recover_spec D.smooth
  rw [D.presentation.card] at h
  exact h

end ECSolve.Count
