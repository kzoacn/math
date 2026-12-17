import ECSolve.PaperSphereCallRate
namespace ECSolve.FineDigits.Sphere
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT StackVM Normalize

variable (D : CurveInput)
def oddResult (account : Accounting D) : Answer :=
  if ready D then (loggedOdd D (reader D (execEval D account))).1
  else Bounds.finiteScan (oddInput D) (oddModulus D)

theorem oddResult_eq (account : Accounting D) : oddResult D account = projectedAnswer D := by
  have h : Ready (oddInput D) (oddModulus D) := projected_ready D
  unfold oddResult
  split
  next hr =>
    rw [loggedOdd,ite_eq_left hr.1]
    dsimp only
    have cap : oddModulus D+1 ≤ radix D ^ width D := by rw [← capacity]; exact capacity' D
    have hB : Odd (radix D) := by
      have ho : Odd (radix D ^ width D) := by rw [← capacity]; exact (input D).hb.pow
      exact (Nat.odd_pow_iff (width_pos D).ne').mp ho
    have sol := search_mixed (oddInput D).smooth (input D).hb (capacity' D) h.odd h.cast h.base
      (oddInput D).Q hB cap (valid_replies D _ (execEval_valid D account hr))
    rw [← (logged_spec _ _ _ _ (reader D (execEval D account))).1] at sol
    exact sol.unique (odd_search (oddInput D).smooth h.odd h.cast h.base (oddInput D).Q)
  · exact Bounds.finiteScan_eq h

theorem exec_result (account : Accounting D) :
    (execAlgorithm D account).1 = complete D (Count.annihilator D) (oddResult D account) := by
  unfold execAlgorithm guarded oddResult
  split <;> rfl

theorem exec_erase (account : Accounting D) : (execAlgorithm D account).1 = execute D := by
  unfold execute
  rw [exec_result,exec_result,oddResult_eq,oddResult_eq]

def finalInput := Tree.pair D.word (encode (projectedAnswer D))

theorem final_eq : execute D = complete D (Count.annihilator D) (projectedAnswer D) := by
  unfold execute
  rw [exec_result,oddResult_eq]

theorem finalProgram : P finalInput execute := by
  have hs : TraceCRT.BinaryPT.Sub CurveInput.word finalInput id := (P.input finalInput).left
  have hz : P finalInput projectedAnswer := P.of_raw (P.input finalInput).right
  have hp := Program.complete (InputBits.input.pull hs) (Count.annihilator_pt.pull hs) hz
  rw [show execute = _ from funext final_eq]
  exact hp

theorem oddWidth (A : CurveInput) (m : ℕ) (h : Ready A m) :
    (encode (inputOdd A m)).width ≤ 2*m.size+5 := by
  have sol := odd_search A.smooth h.odd h.cast h.base A.Q
  let z := odd A.P A.Q m
  have hp : z.period ≤ m := sol.period_le
  have hv : ECIdentity.Search.Valid A.P A.Q z.answer := sol.valid
  have he : z.period = addOrderOf A.P := sol.period
  have hs := Nat.size_le_size hp
  rw [width_encode_prod,width_encode_nat]
  change z.period.size+1+(encode z.answer).width+1 ≤ _
  cases hz : z.answer with
  | none => rw [width_encode_none]; omega
  | some i =>
    rw [hz] at hv
    have hi := Nat.size_le_size (hv.1.le.trans (he ▸ hp))
    rw [width_encode_some,width_encode_nat]
    omega

theorem finalWidth : (finalInput D).width ≤ 50*bitSpan D.q + 50 := by
  have hz := oddWidth (projected D).1 (projected D).2 (projected_ready D)
  rw [← show projectedAnswer D = inputOdd (projected D).1 (projected D).2 from rfl] at hz
  have hm : (oddModulus D).size ≤ bitSpan D.q := by
    have hq := Nat.le_pow_clog (by decide : 1 < 2) D.q
    have hu : 0 < 2^Nat.clog 2 D.q := by positivity
    have hl := oddModulus_le D
    rw [Nat.size_le,bitSpan,pow_add]
    omega
  have hw := D.width_le
  have hq := Nat.size_le_size (Nat.le_pow_clog (by decide : 1 < 2) D.q)
  rw [Nat.size_pow] at hq
  unfold finalInput
  rw [Tree.width]
  unfold oddModulus at hm
  unfold bitSpan at *
  omega

def preResult := (Count.annihilator D,projected D)

theorem primary_steps :
    ∃ (pre post : Machine) (k : ℕ), ∀ T : CurveInput,
      let t := overhead k (bitSpan T.q)
      pre.step^[t] (some pre.start,io T.word.bits []) =
        (none,io (encode (preResult T)).bits []) ∧
      post.step^[t] (some post.start,io (finalInput T).bits []) =
        (none,io (encode (execute T)).bits []) := by
  have preP : P CurveInput.word preResult := Count.annihilator_pt.pair projected_pt
  obtain ⟨pre,a,ha⟩ := polynomial_steps preP
  obtain ⟨post,b,hb⟩ := finalProgram.bitSteps
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  have hu := ((Low.const 100).mul hn).add (Low.const 102)
  obtain ⟨k,hk⟩ := (hu.pow a).add (hu.pow b)
  refine ⟨pre,post,k,fun T => ?_⟩
  have h := hk 0 (bitSpan T.q) (bitSpan_gt_one _)
  dsimp only at h
  constructor
  · refine steps_mono (ha T) (le_trans ?_ (le_trans (Nat.le_add_right _ _) h))
    apply Nat.pow_le_pow_left
    have hq := Nat.size_le_size (Nat.le_pow_clog (by decide : 1 < 2) T.q)
    rw [Nat.size_pow] at hq
    unfold bitSpan
    omega
  · refine steps_mono (hb T) (le_trans ?_ (le_trans (Nat.le_add_left _ _) h))
    apply Nat.pow_le_pow_left
    rw [Tree.bits_length]
    have hw := finalWidth T
    omega
end ECSolve.FineDigits.Sphere
