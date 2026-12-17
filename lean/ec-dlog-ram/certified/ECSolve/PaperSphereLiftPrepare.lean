import ECSolve.PaperSphereLiftAggregate
import ECSolve.PaperSphereAlgorithm

namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity Digits ShortBox.Teich PaperRate PaperRate.LiftedSearch
open Signed TraceRead TraceCRT.BinaryPT Finset
attribute [local instance] Pullback.colOrder
variable (D : CurveInput)

theorem prepare_shift (C : Input D) (T : Payload D) :
    (prepare D C T).val.1.1 ≤ 5 := by
  unfold prepare RAM.chart Uniformizer.prepare Uniformizer.compute Uniformizer.extract
  dsimp only
  unfold Uniformizer.index
  cases he : (List.range 6).find? _ with
  | none => decide
  | some i => exact Nat.le_of_lt_succ (List.mem_range.mp (List.mem_of_find?_eq_some he))

theorem prepare_height (C : Input D) (u : Fin 2 → ℤ) (i : Col (width D)) :
    (Columns.prepare C (radix D) (width_pos D) u).h i ≤ 6*width D+2 := by
  unfold Columns.prepare
  rw [Columns.build_h]
  unfold Columns.rowShift
  apply Nat.le_of_lt_succ
  exact Fin.isLt _

theorem prepare_budget : ∃ k, ∀ (T : CurveInput) (C : Input T) (U : Payload T),
    (prepare T C U).cost ≤ overhead k (bitSpan T.q)*Y (bitSpan T.q)^12 := by
  obtain ⟨j,hj⟩ := limits
  have hlow : Low (fun _ n => overhead j n) := ⟨j,fun _ _ _ => le_rfl⟩
  obtain ⟨k,hk⟩ := Uniformizer.factor_low.mul ((hlow.add (Low.const 6)).pow 6)
  refine ⟨k,fun T C U => ?_⟩
  let n := bitSpan T.q
  have hy : 0 < Y n := pow_pos (Nat.succ_pos _) _
  have hl : truncation T + 6 ≤ (overhead j n+6)*Y n^2 := by
    rw [add_mul]
    exact Nat.add_le_add (hj T).2.2.2.2.2.2.1 (Nat.le_mul_of_pos_right _ (pow_pos hy _))
  unfold prepare RAM.chart
  apply (Uniformizer.prepare_cost ..).trans
  apply (Uniformizer.setup_le _ _).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 6)).trans
  rw [mul_pow _ (Y n^2),← pow_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (hk 0 _ (bitSpan_gt_one _))

def tableCharge (T : Payload D) (t : Rows D) :=
  ∑ ε, ∑ j : Edge.Step (word D), ∑ q : Fin (Edge.quotientCount (word D) j.val) → Choice (depth D),
    (RAM.branchTable (field D) (truncation D) (A D) (degree D) (depth D) (size_gt D)
      (word D) (forms (radix D) (width_pos D) T.h) t (fun m => (allLevel (A D) m).D)
        ε j q).cost

theorem tableCharge_budget : ∃ b, ∀ (T : CurveInput) (C : Input T) (u : Fin 2 → ℤ),
    let U := Columns.prepare C (radix T) (width_pos T) u
    tableCharge T U (prepare T C U).val ≤ overhead b (bitSpan T.q)*Y (bitSpan T.q)^6 := by
  obtain ⟨b,hb⟩ := RAM.branchTables_budget
  exact ⟨b,fun T C u => hb T (word T) _ _ _ (fun _ => rfl)
    (prepare_height T C u) (prepare_shift T C _)⟩

end ECSolve.FineDigits.Sphere
