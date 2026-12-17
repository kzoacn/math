import ECSolve.NormalizeParams
import ECSolve.NormalizeMachine
import ECSolve.DegreeValueBits

/-!
# Supplying the simultaneous prefix algorithm to the search

The binary cost theorem for Degree.prefixValue meets the uniform
interface for a single digit query. PrefixCost.callback handles both
offsets and PrefixCost.scheduled instantiates the field-size parameters.
-/

namespace ECSolve.Normalize.Bits

theorem degree_cost (hsolver : Scalar.PolynomialSolver Gauss.solve) :
    PrefixCost Degree.prefixValue where
  program := by
    intro I X F C B d m N u hF hC hB hd hs hpos hm hsize hu hN hlim
    exact Degree.Bits.prefixValue (C := C) (u := u) hsolver hF hC hB hd hs hpos hm hsize hu hN hlim

end ECSolve.Normalize.Bits
