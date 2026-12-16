import ECSolve.PaperSphereMachine
import ECSolve.PaperSphereDriverRun
import ECSolve.PaperSphereGaussian

namespace ECSolve.FineDigits.Sphere
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT TraceRead DriverSetup
open scoped Real
variable (p : Programs) (T : CurveInput)

/-- The work counter is a mathematical observer. Execution can erase it
without evaluating sums a second time. -/
noncomputable def measured (f : Meter T) : Run Answer :=
  let z := adaptive T (withTables T (metered T f))
  ⟨complete T (Count.annihilator T) z.val.1,
    p.work (bitSpan T.q) + z.cost + (z.val.2.map Batch.work).sum⟩

theorem measured_val (f : Meter T) : (measured p T f).val = DriverSetup.result T := by
  simp only [measured,adaptive_eq,result_eq,final_eq]

theorem measured_cost (f : Meter T) :
    (measured p T f).cost =
      p.work (bitSpan T.q) + (adaptive T (withTables T (metered T f))).cost +
      ((execAlgorithm T (withTables T (metered T f))).2.map Batch.work).sum := by
  simp only [measured,adaptive_eq,packedAlgorithm_eq]

theorem measured_rate {f : ∀ D : CurveInput, Meter D} {a s : ℕ}
    (hf : ∀ D, Meter.Fits (f D) a s) :
    ∃ t : ℕ → ℕ, Specification.rate t (√12) ∧
      ∀ D : CurveInput, Specification.correctPair D (DriverSetup.result D).1 (DriverSetup.result D).2 ∧
        (measured p D (f D)).val = DriverSetup.result D ∧ (measured p D (f D)).cost ≤ t D.q := by
  obtain ⟨k,hk⟩ := meter_budget hf
  obtain ⟨b,hb⟩ := exec_budget k s
  obtain ⟨c,hc⟩ := adaptive_budget
  have h (i : ℕ) : Low (fun _ n => overhead i n) := ⟨i,fun _ _ _ => le_rfl⟩
  obtain ⟨u,hu⟩ := (p.low.add (h c)).add (h b)
  refine ⟨_,clock_rate u s,fun D => ⟨DriverSetup.correct D,measured_val p D _,?_⟩⟩
  rw [measured_cost]
  let n := bitSpan D.q
  let X := Y n^6 * PaperRate.windows s (dimension n) n + Y n^12
  have hy : 0 < Y n := pow_pos (Nat.succ_pos _) _
  have hx : 0 < X := Nat.add_pos_right _ (pow_pos hy 12)
  apply le_trans _ (Nat.mul_le_mul_right X (hu 0 n (bitSpan_gt_one _)))
  dsimp only
  rw [add_mul]
  exact Nat.add_le_add ((Nat.add_le_add_left (hc D _) _).trans (Nat.le_mul_of_pos_right _ hx))
    (hb D _ (fun _ => hk D))

theorem gaussian_rate :
    ∃ p : Programs, p.Valid ∧ ∃ t : ℕ → ℕ, Specification.rate t (√12) ∧
      ∀ D : CurveInput, Specification.correctPair D (DriverSetup.result D).1 (DriverSetup.result D).2 ∧
        (measured p D (gaussian D)).val = DriverSetup.result D ∧
        (measured p D (gaussian D)).cost ≤ t D.q := by
  obtain ⟨q,hq⟩ := programs
  obtain ⟨_,_,hf⟩ := gaussian_budget
  exact ⟨q,hq,measured_rate q hf⟩
end ECSolve.FineDigits.Sphere
