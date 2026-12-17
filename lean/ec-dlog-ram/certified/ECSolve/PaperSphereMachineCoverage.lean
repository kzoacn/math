import ECSolve.PaperSphereMachine

namespace ECSolve.FineDigits.Sphere
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT StackVM DriverSetup

private theorem edit_length (e : Edit) (s : Word) :
    (e.apply s).length ≤ s.length+2 := by
  cases e <;> simp [Edit.apply] <;> omega

theorem output_length (M : Machine) (t : ℕ) (x y : Word)
    (he : M.step^[t] (some M.start,io x []) = (none,io y [])) :
    y.length ≤ x.length+2*t := by
  have inc (z : M.State) : (M.step z).2.main.length ≤ z.2.main.length+2 := by
    rcases z with ⟨_ | q,s⟩
    · exact Nat.le_add_right _ _
    · exact edit_length (M.trans q (observe s)).2.main s.main
  have h (k : ℕ) :
      (M.step^[k] (some M.start,io x [])).2.main.length ≤ x.length+2*k := by
    induction k with
    | zero => simp [io]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (inc _).trans (by omega)
  have hu := h t
  rw [he] at hu
  exact hu

/-- Count one read, one write, and one cursor advance per bit.
The scan buffers are included even when the guard skips the scan. -/
def interfaceWork (T : CurveInput) :=
  3*((T.word.bits.length + (encode (startData T)).bits.length) +
    (T.word.bits.length + (encode (projectedAnswer T)).bits.length) +
    ((finalInput T).bits.length + (encode (execute T)).bits.length))

theorem Programs.coverage (p : Programs) (hp : p.Valid) (T : CurveInput) :
    let n := bitSpan T.q
    overhead p.a n + overhead p.b n + overhead p.c n + interfaceWork T ≤ p.work n := by
  intro n
  obtain ⟨ha,_,hc⟩ := hp T
  have hA := output_length _ _ _ _ ha
  have hC := output_length _ _ _ _ hc
  have hI : T.word.bits.length ≤ 84*n+46 := by
    apply T.bits_le.trans
    have hq := Nat.size_le_size (Nat.le_pow_clog (by decide : 1 < 2) T.q)
    rw [Nat.size_pow] at hq
    unfold n bitSpan
    omega
  have hF : (finalInput T).bits.length ≤ 100*n+100 := by
    rw [Tree.bits_length]
    have := finalWidth T
    unfold n
    omega
  have hP : T.word.bits.length+(encode (projectedAnswer T)).bits.length ≤
      (finalInput T).bits.length := by
    simp only [Tree.bits_length,finalInput,Tree.width]
    omega
  unfold interfaceWork Programs.work n at *
  omega

end ECSolve.FineDigits.Sphere
