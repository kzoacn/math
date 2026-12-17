import ECSolve.PaperSphereLiftPrepare
import ECSolve.PaperSphereLiftCache

namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity Digits ShortBox.Teich PaperRate PaperRate.LiftedSearch
open Signed TraceRead TraceCRT.BinaryPT Finset
attribute [local instance] Pullback.colOrder
variable (D : CurveInput)

def cacheCharge (T : Payload D) (t : Rows D) :=
  ∑ ε, ∑ j : Edge.Step (word D), ∑ q : Fin (Edge.quotientCount (word D) j.val) → Choice (depth D),
    let L := Newton.Formula.Setup.layout (Edge.ordinaryCount (word D) j.val) q
    let S := SphereCRT.primes (field D) (word D) j q L (A D) (radix D) (width D) (top D)
    let p := RAM.branchTable (field D) (truncation D) (A D) (degree D) (depth D) (size_gt D)
      (word D) (forms (radix D) (width_pos D) T.h) t (fun m => (allLevel (A D) m).D)
        ε j q
    RAM.reductionCharge (field D) S p.val

theorem cacheCharge_budget : ∃ b, ∀ (T : CurveInput) (U : Payload T) (t : Rows T),
    cacheCharge T U t ≤ overhead b (bitSpan T.q)*Y (bitSpan T.q)^2 := by
  obtain ⟨c,hc⟩ := RAM.reduction_budget
  obtain ⟨b,hb⟩ := RAM.branch_sum c
  refine ⟨b,fun T U t => hb T (word T) _ _ ?_⟩
  intro ε j q
  exact hc T (word T) j q (Newton.Formula.Setup.layout _ q) _

end ECSolve.FineDigits.Sphere
