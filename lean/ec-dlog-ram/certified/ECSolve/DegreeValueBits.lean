import ECSolve.DegreeRowBits
import ECSolve.JetComputeSlots
import ECSolve.ExpandPProgram

/-!
# A binary program for the prefix evaluator

The phase solver's uniform cost bound is the remaining cost hypothesis.
The prefix correctness theorem is independent of that hypothesis.
-/

namespace ECSolve.Degree.Bits

open TraceCRT.BinaryPT

theorem rowPrograms {run : Scalar.Solver} (hsolver : Scalar.PolynomialSolver run) :
    RowPrograms run where
  ordered := by
    intro I X K hF hP hD d k A o z c hA hK hd hk sk ho hz hc J Y σ f j hj
    exact hA.ordered hK hd hk sk ho hz hc f hj
  interpolate := by
    intro I X K hF hP hD B d k w u v E pool init a e sd hp hi
    exact Expand.Bits.prefixProgram (init := init) a e sd hp hi hsolver

variable {I : Type} {X : I → Tree} {F : I → Primary.Presentation}
    {C : ∀ i, Chart.Input (F i).K} {B d m N : I → ℕ} {u : I → Fin 2 → ℤ}

theorem prefixValue (hsolver : Scalar.PolynomialSolver Gauss.solve)
    (hF : P X F) (hC : P X (fun i => Columns.Bits.source (C i)))
    (hB : Bounds.Sized X B) (hd : Bounds.Sized X d)
    (hs : Small X (fun i => (d i+1)^(d i+1))) (hpos : ∀ i, 0 < d i)
    (hm : P X m) (hsize : ∀ i, m i < B i ^ d i)
    (hu : P X (fun i => (u i 1,u i 0))) (hN : P X N) (hlim : ∀ i, N i < B i ^ d i) :
    P X (fun i => Degree.prefixValue (F i) (C i) (B i) (hpos i) (hsize i) (u i) (N i)) :=
  prefix_of_programs (C := C) (off := u) (rowPrograms hsolver) hF hC hB hd hs hpos
    hm hsize hu hN hlim

end ECSolve.Degree.Bits
