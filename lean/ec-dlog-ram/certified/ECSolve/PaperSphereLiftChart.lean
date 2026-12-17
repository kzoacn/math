import ECSolve.PaperSphereLift

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead ECIdentity Joint FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup
open FineDigits.Signed.Compress FineDigits.Newton.Formula Digits
variable {a n Y d g : ℕ}
attribute [local instance] Pullback.colOrder

variable (B : Presentation) (M : ℕ)

def chart (o : Col a) (A R S : B.K) (x z : Col a → B.K)
    (c : Edge.Label a → B.Kˣ) :=
  Uniformizer.prepare M o A R S x z (c ∘ Expand.labelOrder a)

theorem chart_spec (T : Family.Data (Col a) B.K) (c : Edge.Label a → B.Kˣ)
    (hΔ : T.F.curve.Δ ≠ 0) :
    let t := chart B M T.o T.F.a T.F.r T.F.s T.x T.z c
    t.cost ≤ Uniformizer.setup a M ∧
    (∀ i b, Uniqueness.cut B.K M (TraceRead.Dense.decode
      (Degree.System.fetch t.val.2.1 (i,b)) : PowerSeries B.K) =
        Uniqueness.cut B.K M (T.Y i b)) ∧
    ∀ ε : Degree.Signs a,
      0 < t.val.1.1 ∧ t.val.1.1 ≤ 5 ∧ ∃ V : (PowerSeries B.K)ˣ,
        ((T.path ε).main (T.seed ε)).t = PowerSeries.X^t.val.1.1 * V.val ∧
        Correct B M (load B M a t.val.1.2 (Degree.System.fetch t.val.2.2 ε)).val V
          (Expand.branchBases (T.path ε) (T.seed ε) c) := by
  refine ⟨Uniformizer.prepare_cost _ _ _ _ _ _ _ _, Uniformizer.ordinates_eq M T, ?_⟩
  intro ε
  have hε : ε ∈ (Integration.signedOrder a).val := by
    rw [(Integration.order_spec _).1]
    exact List.mem_toFinset.mp (by rw [(Degree.colLayout a).branches_set]; exact mem_univ _)
  have hf := Degree.System.fetch_tabulate (fun δ =>
    (Uniformizer.slotsAt M T.o T.F.a T.F.r T.F.s T.x T.z (c ∘ Expand.labelOrder a) δ).val) hε
  unfold Degree.System.tabulate at hf
  simp only [chart,Uniformizer.prepare,Uniformizer.allSlots,Expand.Dense.tabulate_val,hf]
  exact prepared B T c ε M hΔ

end ECSolve.ShortBox.Teich.RAM
