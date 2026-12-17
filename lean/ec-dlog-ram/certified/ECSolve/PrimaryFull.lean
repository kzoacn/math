import ECSolve.PrimaryDecode
import ECSolve.CountAnnihilator
import ECSolve.NormalizeInput

/-!
# The general reference solver

The input is a smooth Weierstrass equation over an explicit finite field
and an arbitrary pair of rational points. The executable reference solver
first computes a simultaneous annihilator. It then solves both primary
parts and one odd problem, combining their true base periods. The reference
odd routine evaluates individual terms. A faster routine can replace it
by proving the same output pair on the projected inputs.
-/

namespace ECSolve.Primary

open ECIdentity.Search

def projected (D : CurveInput) : CurveInput × ℕ := oddProblem D (Count.annihilator D)

def projectedAnswer (D : CurveInput) : Answer :=
  let v := projected D
  Normalize.inputOdd v.1 v.2

/-- Also returns the order when the target is outside the subgroup. -/
def reference : CurveInput → Answer := decode Count.annihilator Normalize.inputOdd

/-- The least nonnegative solution or `none`. -/
def result (D : CurveInput) : Option ℕ := (reference D).2

theorem projected_ready (D : CurveInput) : Ready (projected D).1 (projected D).2 :=
  oddProblem_ready (D := D) (Count.annihilator_spec D)

theorem projected_correct (D : CurveInput) :
    Correct (projected D).1.P (projected D).1.Q (projectedAnswer D) := by
  have h := projected_ready D
  exact Normalize.inputOdd_correct (projected D).1 h.odd h.cast h.base

theorem reference_correct (D : CurveInput) : Correct D.P D.Q (reference D) :=
  complete_correct (D := D) (n := Count.annihilator D) (Count.annihilator_spec D)
    (projected_correct D)

theorem reference_period (D : CurveInput) : (reference D).1 = addOrderOf D.P :=
  (reference_correct D).1

section Answers

variable {G : Type*} [AddCommGroup G] {P Q : G} {z : Answer}

theorem Correct.valid (h : Correct P Q z) : Valid P Q z.2 := h.2

theorem Correct.none_iff (h : Correct P Q z) : z.2 = none ↔ ¬ ∃ j : ℕ, j • P = Q := by
  constructor
  · intro he
    have hv := h.valid
    rw [he] at hv
    exact hv
  intro hn
  exact h.valid.unique (show Valid P Q none from hn)

theorem Correct.some_iff (h : Correct P Q z) (j : ℕ) :
    z.2 = some j ↔ j • P = Q ∧ ∀ i : ℕ, i • P = Q → j ≤ i := by
  have hv := h.valid
  constructor
  · intro he
    rw [he] at hv
    exact hv.2
  rintro ⟨hh,hmin⟩
  cases he : z.2 with
  | none => exact (h.none_iff.mp he ⟨j,hh⟩).elim
  | some i =>
    rw [he] at hv
    exact congrArg some (le_antisymm (hv.2.2 j hh) (hmin i hv.2.1))

end Answers

theorem result_none (D : CurveInput) :
    result D = none ↔ ¬ ∃ j : ℕ, j • D.P = D.Q := (reference_correct D).none_iff

theorem result_some (D : CurveInput) (j : ℕ) :
    result D = some j ↔ j • D.P = D.Q ∧ ∀ i : ℕ, i • D.P = D.Q → j ≤ i :=
  (reference_correct D).some_iff j

theorem result_correct (D : CurveInput) :
    (result D = none ↔ ¬ ∃ j : ℕ, j • D.P = D.Q) ∧
    ∀ j : ℕ, result D = some j ↔ j • D.P = D.Q ∧ ∀ i : ℕ, i • D.P = D.Q → j ≤ i :=
  ⟨result_none D,result_some D⟩

theorem complete_eq {D : CurveInput} {z : Answer}
    (hz : Correct (projected D).1.P (projected D).1.Q z) :
    complete D (Count.annihilator D) z = reference D :=
  (complete_correct (D := D) (n := Count.annihilator D)
    (Count.annihilator_spec D) hz).unique (reference_correct D)

#print axioms reference_correct
#print axioms result_none
#print axioms result_some

end ECSolve.Primary
