import ECSolve.PaperSphereVectorRate
import ECSolve.PaperSphereExecute
import ECSolve.PaperSphereLiftPrepare
import ECSolve.PaperSphereFinishRate

namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity Digits ShortBox.Teich PaperRate PaperRate.LiftedSearch
open Signed TraceRead TraceCRT.BinaryPT Finset Newton.Formula.Setup
attribute [local instance] Pullback.colOrder

def rowWork (s n c : ℕ) := tariff n c + s*(n+1)

theorem row_low {s n c : ℕ → ℕ → ℕ} (hs : Low s) (hn : Low n) (hc : Low c) :
    Low (fun p x => rowWork (s p x) (n p x) (c p x)) :=
  (low_tariff hn hc).add (hs.mul (hn.add (Low.const 1)))

theorem gather_cost {a R M n s b c X : ℕ} {B : Presentation} {I : Type} [Fintype I]
    (e : Fin n ≃ I) (f : I → Run (Vector B.K (M+1))) (hx : 0 < X)
    (hs : M+1 ≤ s*X) (hn : Fintype.card I ≤ b) (hc : ∀ i, (f i).cost ≤ c*X) :
    (RAM.gatherRows (a := a) B R M e f).cost ≤ rowWork s b c * X := by
  rw [← Fintype.card_congr e,Fintype.card_fin] at hn
  unfold RAM.gatherRows rowWork
  dsimp only
  rw [add_mul (tariff ..),mul_right_comm s]
  refine Nat.add_le_add ((byOrder_cost e f hc).trans ?_) (Nat.mul_le_mul hs (by omega))
  unfold tariff
  rw [add_mul 4,mul_assoc b,add_mul c]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ hx)
    (Nat.mul_le_mul hn (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hx) _))

theorem output_budget : ∃ k, ∀ (T : CurveInput) (data : Data T) (lo hi J : ℕ),
    outputWork T data lo hi J ≤ overhead k (bitSpan T.q)*Y (bitSpan T.q)^4 := by
  obtain ⟨a,ha⟩ := RAM.part_budget
  obtain ⟨b,hb⟩ := limits
  have h (k : ℕ) : Low (fun _ n => overhead k n) := ⟨k,fun _ _ _ => le_rfl⟩
  have hs := (h b).add (Low.const 1)
  have hr := row_low hs ((Low.const 2).mul Low.dim_low) (row_low hs (h 13) (h a))
  obtain ⟨k,hk⟩ := (h 15).mul ((hr.add ((Low.const 4).mul hs)).add (Low.const 8))
  refine ⟨k,fun T data lo hi J => ?_⟩
  let n := bitSpan T.q
  let X := Y n^4
  have hy : 0 < Y n := pow_pos (Nat.succ_pos _) _
  have hx : 0 < X := pow_pos hy _
  have hm : truncation T+1 ≤ (overhead b n+1)*X := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add ((hb T).2.2.2.2.2.2.1.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide : 2 ≤ 4)))) hx
  have hl : (Project.branches (Columns.indices (width T))).length ≤ overhead 15 n := by
    rw [Project.branches_length,(Degree.colLayout _).length]
    simpa only [Fintype.card_fun,Fintype.card_bool] using signs_bound T
  apply le_trans _ (Nat.mul_le_mul_right X (hk 0 n (bitSpan_gt_one _)))
  dsimp only
  rw [mul_assoc (overhead 15 n)]
  unfold outputWork
  apply le_trans (List.sum_le_length_nsmul _ _ ?_)
  · rw [List.length_map,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hl
  intro x hx'
  obtain ⟨ε,_,rfl⟩ := List.mem_map.mp hx'
  unfold chargedOutput
  dsimp only
  rw [add_mul _ 8,add_mul (rowWork ..),mul_assoc 4]
  refine Nat.add_le_add (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ hm))
    (Nat.le_mul_of_pos_right _ hx)
  unfold RAM.collect
  refine gather_cost _ _ hx hm ((Fintype.card_fin _).le.trans (schedule_length _)) ?_
  intro j
  exact gather_cost _ _ hx hm (choices_bound T _ j (depth_bound T))
    (fun r => ha T _ j r _ lo hi J _ _)

end ECSolve.FineDigits.Sphere
