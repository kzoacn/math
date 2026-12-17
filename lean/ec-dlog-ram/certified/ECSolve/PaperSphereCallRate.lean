import ECSolve.PaperSphereExecuteRate
import ECSolve.PaperSphereCallsCRT

namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity Digits ShortBox.Teich PaperRate PaperRate.LiftedSearch
open Signed TraceRead TraceCRT.BinaryPT Finset Newton.Formula.Setup
attribute [local instance] Pullback.colOrder
variable (D : CurveInput)

noncomputable def calls (data : Data D) (lo hi J : ℕ) :=
  ∑ ε : Degree.Signs (width D), ∑ j : Edge.Step (word D), ∑ r : Fin (Edge.quotientCount (word D) j.val) → Choice (depth D),
    ∑ i : Fin (degree D+1), SphereGrid.nodeCalls D (word D) j r (Newton.Formula.Setup.layout (Edge.ordinaryCount (word D) j.val) r)
      lo hi J (data ε j r i)

theorem calls_budget : ∃ k r, ∀ (T : CurveInput) (data : Data T) (lo hi J : ℕ),
    hi ≤ oddModulus T+1 → J ≤ radius (radix T) (width T) →
    let n := bitSpan T.q
    calls T data lo hi J ≤ overhead k n*(Y n^6*PaperRate.windows r (dimension n) n) := by
  obtain ⟨c,r,hc⟩ := SphereGrid.node_budget
  obtain ⟨k,hk⟩ := RAM.branch_sum c
  refine ⟨k,r,?_⟩
  intro T data lo hi J hhi hj n
  have hn : 2 < bitSpan T.q := by unfold bitSpan; omega
  have hl : hi-lo ≤ 2^bitSpan T.q := by
    rw [bitSpan,pow_add]
    have h := Nat.le_pow_clog (by decide : 1 < 2) T.q
    have hp : 0 < 2^Nat.clog 2 T.q := by positivity
    have hm := oddModulus_le T
    omega
  unfold calls
  apply hk
  intro ε j q
  let f := fun i => SphereGrid.nodeCalls T (word T) j q
    (Newton.Formula.Setup.layout (Edge.ordinaryCount (word T) j.val) q) lo hi J (data ε j q i)
  obtain ⟨i,_,hm⟩ := exists_max_image univ f univ_nonempty
  apply (sum_le_sum (s := univ) fun z hz => hm z hz).trans
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_assoc]
  exact hc T _ j q _ _ hn hl hj

/-- Counts Gaussian invocations. This does not include the arithmetic inside an invocation. -/
noncomputable def countCalls : Accounting D := fun C T lo hi J =>
  ⟨calls D (tables D T (prepare D C T).val) lo hi J,[]⟩

open scoped Real
theorem call_rate :
    ∃ t : ℕ → ℕ, Specification.rate t (√12) ∧
      ∀ T : CurveInput,
        let z := execAlgorithm T (withTables T (countCalls T))
        Specification.correctPair T z.1.1 z.1.2 ∧ (z.2.map Batch.work).sum ≤ t T.q := by
  obtain ⟨k,r,hk⟩ := calls_budget
  obtain ⟨t,ht,he⟩ := exec_rate k r
  refine ⟨t,ht,fun T => he T _ ?_⟩
  intro _ C u lo hi J _ hh hj
  simp only [countCalls,Batch.work,List.map_nil,List.sum_nil,Nat.add_zero]
  exact (hk T _ lo hi J hh hj).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

end ECSolve.FineDigits.Sphere
