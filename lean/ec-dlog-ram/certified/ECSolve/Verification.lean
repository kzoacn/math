import ECSolve.Coverage
import ECSolve.Gauss
import ECSolve.SizeRateThreshold
import ECSolve.ShortcutMachine

/-!
# A deterministic subexponential algorithm for elliptic curve discrete logarithms

For the problem statement alone, see ECSolve.Specification. The constants
below are upper-bound constants obtained from the compiler. Their values
are existential. They need not agree between machines or output formats.

The solver accepts the prime, a monic irreducible polynomial, the five
Weierstrass coefficients and the two points. Its time includes producing
the annihilator, all phase sums, the linear solves, the recovery of the
least logarithm or determination of failure, and output cleanup.
-/

namespace ECSolve
open Primary Specification TraceCRT.BinaryPT Filter Real Turing

theorem algorithm_program : P scaledWord Algorithm.run :=
  Algorithm.pair_program Gauss.polynomial

theorem logarithm_program : P scaledWord Algorithm.result :=
  algorithm_program.snd

/-- A fixed, finite, deterministic single-tape machine returns the least
nonnegative discrete logarithm or the separate failure word. -/
theorem elliptic_discrete_logarithm : ∃ c : ℝ, 0 < c ∧ SearchAt c := by
  obtain ⟨k,h⟩ := Algorithm.search_tape logarithm_program
  exact ⟨_,mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ (k:ℝ))),h⟩

/-- The same time class allows the period to be output even on failure. -/
theorem order_and_logarithm : ∃ c : ℝ, 0 < c ∧ OrderAndSearchAt c := by
  obtain ⟨k,h⟩ := Algorithm.pair_tape algorithm_program
  exact ⟨_,mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ (k:ℝ))),h⟩

/-- Every finite field has a presentation by Specification.every_field.
The same machine works for every such presentation. -/
theorem all_finite_fields.{u} : ∃ c : ℝ, 0 < c ∧ AllFieldsAt.{u} c := by
  obtain ⟨c,hc,h⟩ := order_and_logarithm
  exact ⟨c,hc,h.all_fields⟩

/-- Here the machine, the input and output bits, and the time scale
are displayed together. The universal quantifier over fields and curves
is inside the existential choice of the machine and clock. -/
theorem single_tape :
    ∃ (c : ℝ) (_ : 0 < c) (a s : ℕ), ∃ M : TM0.Machine (Fin (a+3)) (Fin (s+1)),
    ∃ t : ℕ → ℕ,
      Tendsto (fun q => log (t q) / √(log q * log (log q))) atTop (nhds c) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop,
        (t q : ℝ) ≤ exp ((c + ε) * √(log q * log (log q)))) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun q => (t q : ℝ) / (q:ℝ)^ε) atTop (nhds 0)) ∧
      ∀ D : CurveInput, ∃ z : Option ℕ,
        (z = none ↔ ¬ ∃ n : ℕ, n • D.P = D.Q) ∧
        (∀ n : ℕ, z = some n ↔ n • D.P = D.Q ∧ ∀ i : ℕ, i • D.P = D.Q → n ≤ i) ∧
        halts M (input D) (output z) (t D.q) := by
  obtain ⟨c,hc,a,s,M,t,⟨hr,he⟩,hm⟩ := elliptic_discrete_logarithm
  refine ⟨c,hc,a,s,M,t,hr,he,fun _ hε => SizeRate.subpower hr hε,fun D => ?_⟩
  obtain ⟨z,⟨h₀,h₁⟩,h⟩ := hm D
  exact ⟨z,h₀,h₁,h⟩

/-- A fixed number of tapes permits the linear simulation of a stack step. -/
theorem multi_tape :
    ∃ s k : ℕ, ∃ δ : MultiTape.Control (Fin (s+1)), ∃ t : ℕ → ℕ,
      rate t (max 1 (k : ℝ)) ∧ ∀ D : CurveInput, ∃ z : Option ℕ,
        correct D z ∧ MultiTape.Within δ (input D) (output z) (t D.q) :=
  Algorithm.search_multi logarithm_program

theorem multi_tape_both :
    ∃ s k : ℕ, ∃ δ : MultiTape.Control (Fin (s+1)), ∃ t : ℕ → ℕ,
      rate t (max 1 (k : ℝ)) ∧ ∀ D : CurveInput, ∃ r : ℕ, ∃ z : Option ℕ,
        correctPair D r z ∧ MultiTape.Within δ (input D) (pair (number r) (output z)) (t D.q) :=
  Algorithm.pair_multi algorithm_program

/-- A short-order test can run on the original word before any padding. -/
theorem shortcut_steps :
    ∃ M : StackVM.Machine, ∃ b c : ℕ, ∀ D : CurveInput,
      M.step^[if addOrderOf D.P ≤ Normalize.cutoff (Shortcut.limit D) then (D.q.size+3)^b
        else Primary.time D.q c] (some M.start,StackVM.io (input D) []) =
          (none,StackVM.io (pair (number (Algorithm.run D).1) (output (Algorithm.run D).2)) []) := by
  obtain ⟨M,b,c,h⟩ := Shortcut.steps algorithm_program
  refine ⟨M,b,c,fun D => ?_⟩
  rw [input_eq,pair_output_eq,← Shortcut.run_eq]
  exact h D

end ECSolve
