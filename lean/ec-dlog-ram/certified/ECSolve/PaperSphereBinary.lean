import ECSolve.PaperSphereSampleRate

namespace ECSolve.FineDigits.Sphere.Binary
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT StackVM DriverSetup TraceRead
abbrev Bits := Specification.Bits

def output (m : Machine) (t : ℕ) (x : Bits) : Bits :=
  (m.step^[t] (some m.start,io x [])).2.main

variable (B : Binary) (D : CurveInput)

def readInput (x : Bits) := output B.main.pre (overhead B.main.a (bitSpan D.q)) x

theorem readInput_eq (h : B.Valid) :
    B.readInput D (Specification.input D) = (encode (startData D)).bits := by
  rw [readInput,output,Specification.input_eq,(h.1 D).1]
  rfl

abbrev Parsed := Bool × ℕ × ℕ × Front D

/-- RAM stage. The unprojected word is retained for the scan and postprocessor. -/
def middle (a : Accounting D) (x : Bits) : Option (Parsed D) → Run (Bits × List Batch)
  | none => ⟨([],[]),0⟩
  | some (false,_,_,_) =>
    ⟨(output B.main.scan (overhead B.main.b (bitSpan D.q)) x,[]),0⟩
  | some (true,_,_,data) =>
    let z := drive D (packedEval D a) data
    ⟨((encode z.val.1).bits,z.val.2),z.cost⟩

theorem middle_eq (h : B.Valid) (a : Accounting D) :
    B.middle D a (Specification.input D)
      (some (decide (ready D),radix D,width D,front D)) =
      let z := adaptive D a
      (⟨((encode z.val.1).bits,z.val.2),z.cost⟩ : Run _) := by
  by_cases hr : ready D
  · rw [decide_eq_true hr,adaptive,ite_eq_left hr]
    rfl
  · rw [decide_eq_false hr,adaptive,ite_eq_right hr,middle,output,Specification.input_eq,
      (h.1 D).2.1 hr]
    have e : Bounds.finiteScan (oddInput D) (oddModulus D) = projectedAnswer D := Bounds.finiteScan_eq (projected_ready D)
    rw [e]
    simp only [io]

def writeOutput (both : Bool) (x y : Bits) :=
  let z := Specification.pair x y
  if both then output B.main.post (overhead B.main.c (bitSpan D.q)) z
  else output B.log (overhead B.exponent (bitSpan D.q)) z

def code (both : Bool) (z : Answer) :=
  if both then Specification.pair (Specification.number z.1) (Specification.output z.2)
  else Specification.output z.2

theorem writeOutput_eq (h : B.Valid) (both : Bool) :
    B.writeOutput D both (Specification.input D) (encode (projectedAnswer D)).bits =
      code both (DriverSetup.result D) := by
  have hpair : Specification.pair (Specification.input D) (encode (projectedAnswer D)).bits =
      (finalInput D).bits := by rw [Specification.input_eq]; rfl
  unfold writeOutput code
  rw [hpair]
  dsimp only
  split
  · rw [output,(h.1 D).2.2,Specification.pair_output_eq,result_eq]
    simp only [io]
  · rw [output,h.2 D]
    simp only [io]

end ECSolve.FineDigits.Sphere.Binary
