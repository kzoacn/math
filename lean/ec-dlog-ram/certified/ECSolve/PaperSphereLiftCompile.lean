import ECSolve.PaperSphereLiftExecute
import ECSolve.PaperSphereCallRate

namespace ECSolve.FineDigits.Sphere
open Primary TraceRead ECIdentity PaperRate PaperRate.LiftedSearch
open scoped Real

/-- The materialized implementation inherits the accounting theorem
for every sample evaluator respecting the stated cost hypothesis. -/
theorem packed_rate (k r : ℕ) :
    ∃ t : ℕ → ℕ, Specification.rate t (√12) ∧
      ∀ (T : CurveInput) (samples : Accounting T), (ready T → SampleBound T samples k r) →
        let z := packedAlgorithm T (withTables T samples)
        Specification.correctPair T z.1.1 z.1.2 ∧ (z.2.map Batch.work).sum ≤ t T.q := by
  obtain ⟨t,ht,he⟩ := exec_rate k r
  refine ⟨t,ht,fun T samples hs => ?_⟩
  rw [packedAlgorithm_eq]
  exact he T samples hs

/-- Unconditional for the call count, leaving the cost inside each
Gaussian invocation to the separate analytic estimate. -/
theorem packed_call_rate :
    ∃ t : ℕ → ℕ, Specification.rate t (√12) ∧
      ∀ T : CurveInput,
        let z := packedAlgorithm T (withTables T (countCalls T))
        Specification.correctPair T z.1.1 z.1.2 ∧ (z.2.map Batch.work).sum ≤ t T.q := by
  obtain ⟨t,ht,he⟩ := call_rate
  refine ⟨t,ht,fun T => ?_⟩
  rw [packedAlgorithm_eq]
  exact he T

end ECSolve.FineDigits.Sphere
