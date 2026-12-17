import ECSolve.PaperSphereSeeds
import ECSolve.PaperSphereBinary
import ECSolve.PaperSphereDecode

/-! The binary programs are fixed before the field, curve and points are
chosen. D supplies the typed input and its field operations. The RAM driver
takes its chart, both column arrays and the branch decision from the
preprocessor's output. Only the cost observer uses the analytic sums. -/
namespace ECSolve.FineDigits.Sphere.Binary
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT TraceRead DriverSetup
open scoped Real
variable (B : Binary) (D : CurveInput)

/-- The two output modes share the search. A single clock reserves space
for both output routines, including transfers on the small-field branch. -/
def evaluate (a : Accounting D) (both : Bool) (x : Bits) : Run Bits :=
  let header := DriverSetup.decode D (B.readInput D x)
  let search := B.middle D a x header.val
  ⟨B.writeOutput D both x search.val.1,
    B.work (bitSpan D.q) + seedCharge D + header.cost + search.cost + (search.val.2.map Batch.work).sum⟩

/-- Executable value with the auxiliary sample ledger erased. -/
def solve (both : Bool) :=
  (B.evaluate D (fun _ _ _ _ _ => ⟨0,[]⟩) both (Specification.input D)).val

/-- Full tariff, including reconstruction, window arithmetic and Gaussian
evaluation at every sampled prime, scalar, coset and signed branch. -/
noncomputable def timed (both : Bool) :=
  B.evaluate D (account D) both (Specification.input D)

theorem evaluate_val (h : B.Valid) (a : Accounting D) (both : Bool) :
    (B.evaluate D a both (Specification.input D)).val = code both (DriverSetup.result D) := by
  simp only [evaluate,B.readInput_eq D h,decode_eq,B.middle_eq D h,adaptive_eq]
  exact B.writeOutput_eq D h both

theorem erasure (h : B.Valid) (both : Bool) :
    (B.timed D both).val = B.solve D both :=
  (B.evaluate_val D h _ both).trans (B.evaluate_val D h _ both).symm

theorem timed_cost (h : B.Valid) (both : Bool) :
    (B.timed D both).cost =
      B.work (bitSpan D.q) + seedCharge D + decodeSteps D + (adaptive D (account D)).cost +
        ((adaptive D (account D)).val.2.map Batch.work).sum := by
  simp only [timed,evaluate,B.readInput_eq D h,decode_eq,B.middle_eq D h,decodeSteps]

theorem runtime (h : B.Valid) :
    ∃ t : ℕ → ℕ, Specification.rate t (√12) ∧
      ∀ (T : CurveInput) (both : Bool), (B.timed T both).cost ≤ t T.q := by
  obtain ⟨a,ha⟩ := decode_budget
  obtain ⟨e,he⟩ := seedCharge_budget
  obtain ⟨b,hb⟩ := adaptive_budget
  obtain ⟨c,s,hc⟩ := batches_budget
  have l (i : ℕ) : Low (fun _ n => overhead i n) := ⟨i,fun _ _ _ => le_rfl⟩
  obtain ⟨u,hu⟩ := (((B.low.add (l e)).add (l a)).add (l b)).add (l c)
  refine ⟨_,clock_rate u s,fun T both => ?_⟩
  rw [B.timed_cost T h both]
  let n := bitSpan T.q
  let X := Y n^6 * PaperRate.windows s (dimension n) n + Y n^12
  have hy : 0 < Y n := pow_pos (Nat.succ_pos _) _
  have hx : 0 < X := Nat.add_pos_right _ (pow_pos hy 12)
  apply le_trans _ (Nat.mul_le_mul_right X (hu 0 n (bitSpan_gt_one _)))
  dsimp only
  rw [add_mul]
  exact Nat.add_le_add ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (he T) _) (ha T)) (hb T _)).trans
    (Nat.le_mul_of_pos_right _ hx)) (hc T)

/-- One fixed implementation and clock for all explicitly presented
fields. The unit is the charged arithmetic RAM operation specified by
evaluate and its component routines. Binary programs use StackVM steps. -/
theorem end_to_end :
    ∃ B : Binary, B.Valid ∧ ∃ t : ℕ → ℕ, Specification.rate t (√12) ∧
      ∀ D : CurveInput, ∃ r : ℕ, ∃ z : Option ℕ,
        Specification.correctPair D r z ∧
        B.solve D false = Specification.output z ∧
        B.solve D true = Specification.pair (Specification.number r) (Specification.output z) ∧
        ∀ both : Bool, (B.timed D both).val = B.solve D both ∧
          (B.timed D both).cost ≤ t D.q := by
  obtain ⟨M,hM⟩ := exists_valid
  obtain ⟨t,ht,hc⟩ := M.runtime hM
  refine ⟨M,hM,t,ht,fun T => ⟨_,_,DriverSetup.correct T,?_,?_,
    fun both => ⟨M.erasure T hM both,hc T both⟩⟩⟩
  · rw [solve,M.evaluate_val T hM]; simp only [code,Bool.false_eq_true,ite_false]
  · rw [solve,M.evaluate_val T hM]; simp only [code,ite_true]

end ECSolve.FineDigits.Sphere.Binary
