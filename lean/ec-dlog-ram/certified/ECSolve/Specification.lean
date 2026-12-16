import ECSolve.PrimaryInput
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# The problem at the input and output tapes

This statement imports neither the search algorithm nor the complexity
compiler. The field is given by its prime and monic irreducible polynomial.
The nonzero discriminant, irreducibility, primality, and incidence proofs
are input promises. They do not occupy cells of the input tape.

The execution predicate counts Mathlib TM0 transitions, including any
preprocessing, construction of auxiliary data and final tape cleanup.
-/

namespace ECSolve.Specification
open Primary WeierstrassCurve Turing Real Filter

abbrev Bits := List Bool

/-- In a numeric leaf store the low digit first and terminate by 00. -/
def digits : Bits → Bits
  | [] => [false,false]
  | b :: bs => true :: b :: digits bs

def number (n : ℕ) := digits n.bits

/-- A pair is 01 followed by the two codes in order. -/
def pair (x y : Bits) : Bits := false :: true :: (x ++ y)

def residues {p : ℕ} : List (ZMod p) → Bits
  | [] => number 0
  | x :: xs => pair (number x.val) (residues xs)

def element (F : Presentation) (x : F.K) := residues (List.ofFn x.coeffs)

def point (F : Presentation) {W : Affine F.K} : W.Point → Bits
  | .zero => number 0
  | .some x y _ => pair (element F x) (element F y)

def input (D : CurveInput) : Bits :=
  let F := D.presentation
  let W := D.W
  let e := element F
  let field := pair (number F.p) (residues F.modulus.cs)
  let curve := pair (e W.a₁) (pair (e W.a₂) (pair (e W.a₃) (pair (e W.a₄) (e W.a₆))))
  pair field (pair curve (pair (point F D.P) (point F D.Q)))

def output : Option ℕ → Bits
  | none => number 0
  | some n => pair (number n) (number 0)

theorem no_solution : output none = [false,false] := rfl
theorem log_zero : output (some 0) = [false,true,false,false,false,false] := rfl

/-- No input promise about the relation between the two points. -/
def correct (D : CurveInput) (z : Option ℕ) : Prop :=
  (z = none ↔ ¬ ∃ j : ℕ, j • D.P = D.Q) ∧
  ∀ j : ℕ, z = some j ↔ j • D.P = D.Q ∧ ∀ i : ℕ, i • D.P = D.Q → j ≤ i

/-- One output carrying both the least positive period and the logarithm. -/
def correctPair (D : CurveInput) (r : ℕ) (z : Option ℕ) : Prop :=
  IsLeast {m : ℕ | 0 < m ∧ m • D.P = 0} r ∧ correct D z

/-- Blank 0, input symbols 1 and 2, an arbitrary fixed finite work alphabet. -/
def tape {a : ℕ} (w : Bits) : Tape (Fin (a+3)) :=
  Tape.mk₁ (w.map fun b => if b then (2 : Fin (a+3)) else 1)

/-- Start in state 0. Halt with just the answer on the tape and the
head over its first symbol. -/
def halts {a s : ℕ} (M : TM0.Machine (Fin (a+3)) (Fin (s+1)))
    (w v : Bits) (t : ℕ) : Prop :=
  ∃ j ≤ t, ∃ q : Fin (s+1),
    (fun u : Option (TM0.Cfg (Fin (a+3)) (Fin (s+1))) => u.bind (TM0.step M))^[j]
      (some ⟨0,tape w⟩) = some ⟨q,tape v⟩ ∧
    TM0.step M ⟨q,tape v⟩ = none

/-- The constant refers to a uniform upper bound. Different inputs of the
same field size may take different numbers of steps. -/
def rate (t : ℕ → ℕ) (c : ℝ) : Prop :=
  Tendsto (fun q => log (t q) / √(log q * log (log q))) atTop (nhds c) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop,
    (t q : ℝ) ≤ exp ((c + ε) * √(log q * log (log q)))

/-- A single finite transition table, with no advice depending on q. -/
def SearchAt (c : ℝ) : Prop :=
  ∃ a s : ℕ, ∃ M : TM0.Machine (Fin (a+3)) (Fin (s+1)), ∃ t : ℕ → ℕ,
    rate t c ∧ ∀ D : CurveInput, ∃ z : Option ℕ,
      correct D z ∧ halts M (input D) (output z) (t D.q)

def OrderAndSearchAt (c : ℝ) : Prop :=
  ∃ a s : ℕ, ∃ M : TM0.Machine (Fin (a+3)) (Fin (s+1)), ∃ t : ℕ → ℕ,
    rate t c ∧ ∀ D : CurveInput, ∃ r : ℕ, ∃ z : Option ℕ,
      correctPair D r z ∧ halts M (input D) (pair (number r) (output z)) (t D.q)

end ECSolve.Specification
