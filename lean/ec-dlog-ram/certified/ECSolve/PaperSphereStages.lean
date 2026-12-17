import ECSolve.PaperSphereFallback
import ECSolve.PaperSphereLiftCompile

namespace ECSolve.FineDigits.Sphere
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT StackVM
open scoped Real

/-- The projected answer is produced by the search or by the small-field scan.
Both the final machine and the charge refer to that same result. -/
def Stages (pre post scan : Machine) (a b : ℕ) (T : CurveInput)
    (samples : Accounting T) (t : ℕ) : Prop :=
  let n := bitSpan T.q
  let z := packedAlgorithm T (withTables T samples)
  let y := oddResult T (withTables T samples)
  let x := Tree.pair T.word (encode y)
  pre.step^[overhead a n] (some pre.start,io T.word.bits []) =
    (none,io (encode (preResult T)).bits []) ∧
  (¬ready T → scan.step^[overhead b n] (some scan.start,io T.word.bits []) =
    (none,io (encode y).bits [])) ∧
  post.step^[overhead a n] (some post.start,io x.bits []) =
    (none,io (encode z.1).bits []) ∧
  z.1 = packedExecute T ∧ Specification.correctPair T z.1.1 z.1.2 ∧
  overhead a n + overhead b n + overhead a n + (z.2.map Batch.work).sum ≤ t

theorem stages_rate (k r : ℕ) :
    ∃ (pre post scan : Machine) (a b : ℕ) (t : ℕ → ℕ), Specification.rate t (√12) ∧
      ∀ (T : CurveInput) (samples : Accounting T), (ready T → SampleBound T samples k r) →
        Stages pre post scan a b T samples (t T.q) := by
  obtain ⟨pre,post,a,hp⟩ := primary_steps
  obtain ⟨scan,b,hs⟩ := fallback_steps
  obtain ⟨c,hc⟩ := exec_budget k r
  have h (i : ℕ) : Low (fun _ n => overhead i n) := ⟨i,fun _ _ _ => le_rfl⟩
  obtain ⟨u,hu⟩ := (((h a).add (h b)).add (h a)).add (h c)
  refine ⟨pre,post,scan,a,b,_,clock_rate u r,fun T samples he => ?_⟩
  simp only [Stages,packedAlgorithm_eq,oddResult_eq,exec_erase,packedExecute_eq]
  refine ⟨(hp T).1,hs T,(hp T).2,True.intro,execute_correct T,?_⟩
  let n := bitSpan T.q
  let X := Y n^6 * PaperRate.windows r (dimension n) n + Y n^12
  have hy : 0 < Y n := pow_pos (Nat.succ_pos _) _
  have hx : 0 < X := Nat.add_pos_right _ (pow_pos hy 12)
  apply le_trans _ (Nat.mul_le_mul_right X (hu 0 n (bitSpan_gt_one _)))
  dsimp only
  rw [add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hx) (hc T samples he)

/-- Partial cost model counting Gaussian invocations, with the three
binary programs charged in individual transitions. -/
theorem stages_calls :
    ∃ (pre post scan : Machine) (a b : ℕ) (t : ℕ → ℕ), Specification.rate t (√12) ∧
      ∀ T : CurveInput, Stages pre post scan a b T (countCalls T) (t T.q) := by
  obtain ⟨k,r,hk⟩ := calls_budget
  obtain ⟨pre,post,scan,a,b,t,ht,he⟩ := stages_rate k r
  refine ⟨pre,post,scan,a,b,t,ht,fun T => he T _ ?_⟩
  intro _ C u lo hi J _ hh hj
  simp only [countCalls,Batch.work,List.map_nil,List.sum_nil,Nat.add_zero]
  exact (hk T _ lo hi J hh hj).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

end ECSolve.FineDigits.Sphere
