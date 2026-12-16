import ECSolve.PaperSphereDriverControl
import ECSolve.PaperSphereLiftExecute

namespace ECSolve.FineDigits.Sphere.DriverSetup
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT Normalize Normalize.Driver TraceRead
variable (D : CurveInput) (account : Accounting D)

/-- The header provides both payloads. On the small branch the scan
has its own binary machine and there is no request-control loop. -/
def adaptive : Run (Answer × List Batch) :=
  if ready D then drive D (packedEval D account) (front D)
  else ⟨(Bounds.finiteScan (oddInput D) (oddModulus D),[]),0⟩

theorem adaptive_eq :
    (adaptive D account).val = (projectedAnswer D,(packedAlgorithm D account).2) := by
  rw [← oddResult_eq D account,packedAlgorithm_eq]
  unfold adaptive oddResult execAlgorithm guarded
  rw [packedEval_eq]
  split
  next h =>
    rw [(drive_spec _ _ h).1]
    simp only [LiftedSearch.run,Prod.mk.eta]
  · rfl

theorem adaptive_cost :
    (adaptive D account).cost ≤
      (overhead 4 (bitSpan D.q)+1) * control (oddModulus D) := by
  unfold adaptive
  split
  next h =>
    rw [(drive_spec D _ h).2]
    apply Nat.mul_le_mul_right
    apply Nat.add_le_add_right
    rw [(drive_spec D _ h).1,packedEval_eq]
    have hl := (guarded_correct D _ (execEval_valid D account)).2.1
    rw [guarded,ite_eq_left h,LiftedSearch.run] at hl
    exact hl
  · exact Nat.zero_le _

theorem adaptive_budget : ∃ k, ∀ (T : CurveInput) (samples : Accounting T),
    (adaptive T samples).cost ≤ overhead k (bitSpan T.q) := by
  have ho : Low (fun _ n => overhead 4 n) := ⟨4,fun _ _ _ => le_rfl⟩
  have hp := ho.add (Low.const 1)
  obtain ⟨k,hk⟩ := hp.mul ((Low.const 256).mul (hp.pow 2))
  refine ⟨k,fun T samples => (adaptive_cost T samples).trans
    (le_trans ?_ (hk 0 _ (bitSpan_gt_one _)))⟩
  have hl := log_bound (oddModulus_le T)
  dsimp only
  unfold control
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

def result : Answer :=
  complete D (Count.annihilator D) (adaptive D (fun _ _ _ _ _ => ⟨0,[]⟩)).val.1

theorem result_eq : result D = execute D := by
  rw [result,adaptive_eq,final_eq]

theorem correct : Specification.correctPair D (result D).1 (result D).2 := by
  rw [result_eq]
  exact execute_correct D

end ECSolve.FineDigits.Sphere.DriverSetup
