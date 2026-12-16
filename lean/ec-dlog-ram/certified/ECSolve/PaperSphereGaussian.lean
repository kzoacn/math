import ECSolve.PaperSphereMeter
import ECSolve.PaperSphereCallsNode

namespace ECSolve.FineDigits.Sphere
open ECIdentity Digits Primary PaperRate PaperRate.LiftedSearch Newton.Formula

noncomputable def gaussian (T : CurveInput) : Meter T := fun j r lo hi J b =>
  SphereGrid.nodeCharge T (word T) j r (Setup.layout (Edge.ordinaryCount (word T) j.val) r)
    lo hi J b

theorem gaussian_budget : ∃ k s, ∀ T, Meter.Fits (gaussian T) k s := by
  obtain ⟨k,s,h⟩ := SphereGrid.node_charge_budget
  exact ⟨k,s,fun T j r _ _ _ b => h T (word T) j r (Setup.layout _ r) b⟩

end ECSolve.FineDigits.Sphere
