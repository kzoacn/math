import ECSolve.PaperSphereDriverHeader

namespace ECSolve.FineDigits.Sphere.DriverSetup
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT Normalize Normalize.Driver TraceRead

/-- Per-request integer RAM charge. The three stages have at most
3*clog 2 m+3 tests. Allow one full pass through the pending binds,
binary powering for growth, request construction, the two transcript
maps, and the delivery arithmetic. The callback has its own batch. -/
def control (m : ℕ) := 256*(3*Nat.clog 2 m+4)^2

variable {K α : Type}
def follow (m : ℕ) (get : Request → K × Batch) :
    Driver.Plan K α → Run (α × List (Request × Batch))
  | .done a => ⟨(a,[]),control m⟩
  | .read q next =>
    let x := get q
    let z := follow m get (next x.1)
    ⟨(z.val.1,(q,x.2)::z.val.2),z.cost+control m⟩

theorem follow_eq (m : ℕ) (get : Request → K × Batch) (p : Driver.Plan K α) :
    (follow m get p).val = readPlan get p ∧
    (follow m get p).cost = ((follow m get p).val.2.length+1)*control m := by
  induction p with
  | done => simp [follow,readPlan]
  | read q next ih =>
    obtain ⟨hv,hc⟩ := ih (get q).1
    simp only [follow,readPlan,hc,hv,List.length_cons]
    exact ⟨trivial,(Nat.succ_mul _ _).symm⟩

variable (D : CurveInput) (f : Eval D)

def cached (C : Input D) (t s : Payload D) : Request → (field D).K × Batch
  | .base n => scanAll (f C t 1 n) (radius (radix D) (width D)+1)
  | .mark n => scanAll (f C s 0 n) (radius (radix D) (width D)+1)

theorem cached_eq (C : Input D) :
    cached D f C (Columns.prepare C (radix D) (width_pos D) 0)
        (Columns.prepare C (radix D) (width_pos D) Chart.Input.second) =
      reader D f C := by
  funext q
  cases q <;> rfl

def drive : Front D → Run (Answer × List Batch)
  | .inl z => ⟨(z,[]),control (oddModulus D)⟩
  | .inr (u,m,C,t,s) =>
    let z := follow m (cached D f C t s) (Driver.program (field D).K m)
    let y := deliver u (z.val.1,z.val.2.map Prod.fst)
    ⟨(y.pair,z.val.2.map Prod.snd),z.cost⟩

theorem drive_spec (hr : ready D) :
    (drive D f (front D)).val = loggedOdd D (reader D f) ∧
      (drive D f (front D)).cost =
        ((drive D f (front D)).val.2.length+1)*control (oddModulus D) := by
  unfold loggedOdd
  rw [ite_eq_left hr.1]
  simp only [front,logged]
  split
  · rename_i r h
    split
    next i hi => rw [Option.some.inj (hi.symm.trans h)]; simp [drive,Result.pair]
    next => grind
  · simp only [drive,cached_eq,List.length_map]
    constructor
    · rw [(follow_eq ..).1]
      split
      · grind
      · rfl
    · exact (follow_eq ..).2

end ECSolve.FineDigits.Sphere.DriverSetup
