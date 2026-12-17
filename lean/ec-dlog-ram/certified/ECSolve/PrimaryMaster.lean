import ECSolve.PrimaryFull
import ECSolve.PrimaryTime
import ECSolve.NormalizeInputBits
import ECSolve.CountAnnihilatorPT

/-!
# Cost composition on the exact projected inputs

The binary annihilator program and all primary work are included here.
The remaining numerical program obligation is fast evaluation of the odd
search on the one family of projected instances. `via_callback` reduces
that obligation to the chart-level prefix programs.
-/

namespace ECSolve.Primary

open ECSolve.TraceCRT.BinaryPT StackVM

abbrev oddInput (D : CurveInput) : CurveInput := (projected D).1
abbrev oddModulus (D : CurveInput) : ℕ := (projected D).2

theorem oddInput_q (D : CurveInput) : (oddInput D).q = D.q :=
  oddProblem_q D (Count.annihilator D)

private theorem ready_size {V : CurveInput} {m q : ℕ} (h : Ready V m) (he : V.q = q) :
    m ≤ 2*(q+1) := he ▸ h.size

theorem oddModulus_le (D : CurveInput) : oddModulus D ≤ 2*(D.q+1) :=
  ready_size (m := oddModulus D) (q := D.q) (projected_ready D) (oddInput_q D)

theorem scaled_input : P scaledWord id := InputBits.input.scaled CurveInput.q

theorem count_program : P scaledWord Count.annihilator :=
  Count.annihilator_pt.scaled CurveInput.q

theorem projected_pt : P CurveInput.word projected :=
  Program.oddProblem InputBits.input Count.annihilator_pt

theorem projected_program : P scaledWord projected :=
  projected_pt.scaled CurveInput.q

theorem oddModulus_program : P scaledWord oddModulus := projected_program.snd

theorem reference_program
    (hz : P scaledWord projectedAnswer) : P scaledWord reference :=
  Program.complete scaled_input count_program hz

theorem result_program
    (hz : P scaledWord projectedAnswer) : P scaledWord result :=
  (reference_program hz).snd

theorem result_steps (h : P scaledWord result) :
    ∃ M : Machine, ∃ c : ℕ, ∀ D : CurveInput,
      M.step^[time D.q c] (some M.start,io D.word.bits []) =
        (none,io (encode (result D)).bits []) :=
  scaled_steps h

theorem result_machine
    (hz : P scaledWord projectedAnswer) :
    ∃ M : Machine, ∃ c : ℕ, ∀ D : CurveInput,
      M.step^[time D.q c] (some M.start,io D.word.bits []) =
        (none,io (encode (result D)).bits []) :=
  result_steps (result_program hz)

section Callback

variable {b d : CurveInput → ℕ}
  {make : ∀ D : CurveInput, Chart.Input D.K → Normalize.Driver.Prefixes D.K}

/-- The odd task has the original field. Its modulus is bounded by
twice q + 2, even when the two primary components are trivial. -/
theorem via_callback
    (hd : P scaledWord d) (hs : Small scaledWord d) (hb : ∀ D, Odd (b D))
    (hsize : ∀ D, oddModulus D < b D ^ d D)
    (ok : ∀ D, Normalize.Computes (make D) (hsize D))
    (impl : Normalize.Bits.Callback scaledWord d oddModulus make) :
    P scaledWord projectedAnswer := by
  have hv := projected_program
  exact Normalize.Bits.inputOdd_program (D := oddInput) (m := oddModulus)
    (make := make) hv.fst hv.snd hd hs hb hsize (fun D => (projected_ready D).odd)
    (fun D => (projected_ready D).cast) (fun D => (projected_ready D).base) ok impl

theorem callback_steps
    (hd : P scaledWord d) (hs : Small scaledWord d) (hb : ∀ D, Odd (b D))
    (hsize : ∀ D, oddModulus D < b D ^ d D)
    (ok : ∀ D, Normalize.Computes (make D) (hsize D))
    (impl : Normalize.Bits.Callback scaledWord d oddModulus make) :
    ∃ M : Machine, ∃ c : ℕ, ∀ D : CurveInput,
      M.step^[time D.q c] (some M.start,io D.word.bits []) =
        (none,io (encode (result D)).bits []) :=
  result_machine (via_callback hd hs hb hsize ok impl)

end Callback

#print axioms result_machine
#print axioms callback_steps

end ECSolve.Primary
