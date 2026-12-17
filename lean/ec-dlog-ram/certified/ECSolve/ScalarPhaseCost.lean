import ECSolve.ScalarPPhase

/-!
# Cost interface for the uniform phase solver

The numerical work allowance is a fixed polynomial in a precision
parameter raised to one more than the number of variables. The tree
can include internally generated padding.
-/

namespace ECSolve.Scalar

open ECSolve.TraceCRT.BinaryPT

def phaseCost (D L M T : ℕ) :=
  (D + Nat.clog 2 (L+2) + Nat.clog 2 (M+2) + T + 2)^(D+1)

def PolynomialSolver (run : Solver) : Prop :=
  ∀ {I : Type} {X : I → Tree} {D L M T : I → ℕ},
    Small X (fun i => phaseCost (D i) (L i) (M i) (T i)) → PSolver X D L M T run

end ECSolve.Scalar
