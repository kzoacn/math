import ECSolve.PaperSphereDriverSetup

namespace ECSolve.FineDigits.Sphere.DriverSetup
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT StackVM Normalize
open scoped Columns.Bits
variable (D : CurveInput)

abbrev Front := (ℕ × Option ℕ) ⊕
  (Mode × ℕ × Input D × Payload D × Payload D)

def front : Front D :=
  let A := oddInput D
  match hs : shortOrder A.P (LiftedSearch.width D) with
  | some r => .inl (r,trial A.P A.Q r 0)
  | none =>
    let m := oddModulus D
    let C := ((shortOrder_none hs).route m A.Q).ready.input
    .inr (select m A.P A.Q,m,C,Columns.prepare C (radix D) (width_pos D) 0,
      Columns.prepare C (radix D) (width_pos D) Chart.Input.second)

def representation : Front D → Tree
  | .inl p => encode (false,p)
  | .inr (u,m,C,t,s) => encode (true,u,m,Normalize.Bits.data C,t,s)

def prepared := representation D (front D)

theorem front_program : P CurveInput.word prepared := by
  have hD := projected_pt.fst
  have hf := InputBits.field (InputBits.presentation hD)
  have hW := InputBits.curve hD
  have hp := InputBits.base hD
  have hq := InputBits.target hD
  apply short_test.optionCases
  · intro J Y σ s hn
    have route j := (shortOrder_none (hn j)).route (oddModulus (σ j)) (oddInput (σ j)).Q
    have hu := Normalize.Bits.select_program (hf.pull s) (hW.pull s) (hp.pull s) (hq.pull s)
      (projected_pt.snd.pull s)
    have hv := Normalize.Bits.selected_point (hf.pull s) (hW.pull s) (hp.pull s) (hq.pull s) hu
    have hi := Normalize.Bits.input_program (hf.pull s) (hW.pull s) (hp.pull s) hv
      (fun j => (route j).ready)
    let C := fun j => (route j).ready.input
    have h₀ := Columns.Bits.prepare_zero (C := C) (hf.pull s) hi (radix_program.pull s)
      (width_program.pull s) (width_small.pull s) (fun j => width_pos (σ j))
    have h₁ := Columns.Bits.prepare_second (C := C) (hf.pull s) hi (radix_program.pull s)
      (width_program.pull s) (width_small.pull s) (fun j => width_pos (σ j))
    apply ((P.const Y true).pair
      (hu.pair ((projected_pt.snd.pull s).pair (hi.pair (h₀.pair h₁))))).raw.congr
    intro j
    unfold prepared front
    dsimp only
    split
    · grind
    · rfl
  intro J Y σ s r he hr
  have sr : Small Y r := ((Normalize.Bits.cutoff_small width_small).pull s).mono
    fun j => (shortOrder_some (he j)).2.2
  have ha := Normalize.Bits.trial_program (hf.pull s) (hW.pull s) (hp.pull s) (hq.pull s)
    (Normalize.Bits.point_zero Y _) hr sr
  apply ((P.const Y false).pair (hr.pair ha)).raw.congr
  intro j
  unfold prepared front
  dsimp only
  split
  next h => rw [Option.some.inj (h.symm.trans (he j))]; rfl
  next h => grind

end ECSolve.FineDigits.Sphere.DriverSetup
