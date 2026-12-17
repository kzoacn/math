/-
Comparator solution for `PolyTime.Challenge`: the project's single-tape theorem
`BinaryDLP.polynomial_time` composed with the bridge `PolyTime.Bridge`.
-/
import PolyTime.Bridge
import BinaryPT.Solve

namespace BinaryDLP

open ComplexityTheory

theorem isPolyTime_binaryDiscreteLog : IsPolyTime binaryDiscreteLog :=
  isPolyTime_binaryDiscreteLog_of_polynomialTime polynomial_time

end BinaryDLP
