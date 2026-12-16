import ECSolve.Algorithm
import ECSolve.NormalizeParams
import ECSolve.CountAnnihilatorPT
import ECSolve.PrimaryMaster
import ECSolve.TraceCRTRelabel
import ECSolve.TraceCRTMultiBound

/-!
# Composition of the binary program

Separate the remaining cost lemma for the simultaneous prefix routine.
The reduction from a scaled implementation of this routine to either
of the two concrete machine models includes the field-size test, the
short scan, the multiplication by the complementary primary factors,
and the production of the binary output.
-/

namespace ECSolve.Algorithm
open Primary TraceCRT.BinaryPT Bounds Normalize.Bits Filter Real ECIdentity.Rate Turing

variable {I : Type} {X : I → Tree} {m : I → ℕ} {D : I → CurveInput}

theorem large_program (hc : PrefixCost Degree.prefixValue) (hD : P X D) (hm : P X m)
    (hr : ∀ i, Ready (D i) (m i))
    (hB : Sized X (fun i => oddRadix (D i).q))
    (hd : Sized X (fun i => columns (D i).q))
    (hs : Small X (fun i => (columns (D i).q+1)^(columns (D i).q+1)))
    (ht : ∀ i, tableSize (D i).q ≤ (D i).q) :
    P X (fun i => Normalize.inputOdd (D i) (m i)) := by
  have hm' := fun i => room (hr i)
  have cb := hc.callback (InputBits.presentation hD) hB hd hs (fun _ => columns_pos _)
    hm hm' (fun i => oddRadix_capacity (hr i).size)
  exact inputOdd_program hD hm hd.program hd.small (fun _ => oddRadix_odd _) hm'
    (fun i => (hr i).odd) (fun i => (hr i).cast) (fun i => (hr i).base)
    (fun i => computes (D i).presentation (columns_pos _) (hm' i) (ht i)
      (oddRadix_odd _) (hr i).odd) cb

theorem odd_program (hc : PrefixCost Degree.prefixValue) (hD : P X D)
    (hm : P (scaled X (fun i => (D i).q)) m) (hr : ∀ i, Ready (D i) (m i)) :
    P (scaled X (fun i => (D i).q)) (fun i => odd (D i) (m i)) := by
  let q := fun i => (D i).q
  have hq : P X q := InputBits.order (InputBits.presentation hD)
  have h : P (scaled X q) (fun i => Normalize.inputOdd (D i) (m i)) := by
    apply fields (hD.scaled q) hm hr (sized_pool hq)
    intro J Y σ hσ ht
    exact large_program hc ((hD.scaled q).pull hσ) (hm.pull hσ) (fun j => hr (σ j))
      ((sized_radix hq).pull hσ) ((sized_columns hq).pull hσ)
      ((small_blocks X q).pull hσ) ht
  exact h.congr (fun i => (odd_eq (hr i)).symm)

theorem run_program (hc : PrefixCost Degree.prefixValue) : P scaledWord run := by
  have hz := odd_program (D := oddInput) (m := oddModulus) hc projected_pt.fst
    (projected_pt.snd.scaled (fun i => (oddInput i).q)) projected_ready
  rw [show (fun i => (oddInput i).q) = CurveInput.q from funext oddInput_q] at hz
  exact Program.decode (ann := Count.annihilator) (odd := odd) scaled_input count_program hz

theorem result_program (hc : PrefixCost Degree.prefixValue) : P scaledWord result :=
  (run_program hc).snd

theorem q_program : P CurveInput.word CurveInput.q := InputBits.order (InputBits.presentation InputBits.input)

theorem encoded_width : Small (fun D : CurveInput => encode D.q) (fun D => D.word.width) := by
  let V := fun D : CurveInput => encode D.q
  apply (((Small.const V 42).mul (Small.width V)).add (Small.const V 23)).mono
  intro D
  dsimp only [V]
  rw [width_encode_nat]
  have := D.width_le
  omega

/-- The single-tape alphabet and state set are fixed before the field,
curve and points are chosen. The budget counts transitions on the original
input and has no externally provided padding. -/
theorem one_tape_of_prefix (hc : PrefixCost Degree.prefixValue) :
    ∃ a s k : ℕ, ∃ M : TM0.Machine (Fin (a+3)) (Fin (s+1)), ∃ time : ℕ → ℕ,
      (∀ D : CurveInput, TapeWithin M D.word.bits (encode (result D)).bits (time D.q)) ∧
      Tendsto (fun u => log (time u) / lScale u) atTop (nhds (2 * max 1 (k : ℝ))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop,
        (time u : ℝ) ≤ exp ((2 * max 1 (k : ℝ) + ε) * lScale u) :=
  (result_program hc).oneTape_subexponential q_program encoded_width

theorem multi_tape_of_prefix (hc : PrefixCost Degree.prefixValue) :
    ∃ s k : ℕ, ∃ δ : MultiTape.Control (Fin (s+1)), ∃ time : ℕ → ℕ,
      (∀ D : CurveInput, MultiTape.Within δ D.word.bits (encode (result D)).bits (time D.q)) ∧
      Tendsto (fun u => log (time u) / lScale u) atTop (nhds (max 1 (k : ℝ))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop,
        (time u : ℝ) ≤ exp ((max 1 (k : ℝ) + ε) * lScale u) :=
  (result_program hc).multiTape_subexponential q_program encoded_width

end ECSolve.Algorithm
