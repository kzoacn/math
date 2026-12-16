import ECSolve.GaussTape
import ECSolve.HKZRoutine

/-!
# Deterministic approximation of quadratic phase sums

* `valid` proves the dyadic error bound for the integer phase interface.
* `polynomial` supplies a uniform binary program for that interface.
* `one_tape` gives a single numbered Turing machine for all dimensions,
  rational coefficients, positive moduli and precisions. Its only input
  is the binary word of the request. For N input bits and b requested
  bits after the binary point, its time is (N+b+2)^(C(d+1)) for a fixed C.
-/

namespace ECSolve.Gauss
open ECSolve.Scalar ECSolve.TraceCRT.BinaryPT Turing

theorem gram_program : Program.GramProgram HKZ.run := by
  intro I X r G hr hs hg hsymm hpos
  exact (HKZ.Program.run_packed hr hs hg
    (fun i => HKZ.valid_of_definite (hsymm i) (hpos i))).fst

theorem polynomial : PolynomialSolver solve :=
  Program.polynomial hkz_correct gram_program

theorem solver : Valid solve ∧ PolynomialSolver solve := ⟨valid,polynomial⟩

theorem one_tape :
    ∃ a s C : ℕ, ∃ M : TM0.Machine (Fin (a+3)) (Fin (s+1)), ∀ u : Request,
      TapeWithin M u.code.bits (encode u.answer).bits (Request.time C u) ∧
      ‖dyadic (u.b+2) u.answer - u.f.total‖ ≤ 1 / 2^u.b :=
  Request.tape_of_gram gram_program

#print axioms solver
#print axioms one_tape

end ECSolve.Gauss
