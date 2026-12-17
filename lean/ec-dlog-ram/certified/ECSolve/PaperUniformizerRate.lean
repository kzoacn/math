import ECSolve.PaperUniformizerOrder
import ECSolve.PaperFineRate

namespace ECSolve.Uniformizer
open FineDigits PaperRate PaperRate.LiftedSearch Primary TraceCRT.BinaryPT

theorem compute_estimate {m H Y : ℕ} (hh : 0 < H) (hy : 0 < Y) (hm : m ≤ H*Y^2) :
    computeWork (2*m) ≤ (6000000*(8*H)^6)*Y^12 := by
  let l := 2*m+6
  have hl : l ≤ 8*H*Y^2 := by
    have ht : 0 < H*Y^2 := by positivity
    unfold l
    rw [mul_assoc]
    omega
  have hpow : l^2 ≤ l^6 := Nat.pow_le_pow_right (by unfold l; omega) (by decide)
  calc
    _ = 11000*l^4*(512*l^2)+100*l^2 := by rfl
    _ ≤ 6000000*l^6 := by nlinarith only [hpow,Nat.zero_le (l^6)]
    _ ≤ 6000000*(8*H*Y^2)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
    _ = _ := by ring

theorem fine_budget : ∃ k, ∀ D : CurveInput,
    let M := 2*order (input D).B (input D).d (radix D) (width D)
    computeWork M ≤ overhead k (bitSpan D.q)*(input D).B^12 := by
  obtain ⟨j,hj⟩ := order_le
  have hlow : Low (fun _ n => overhead j n) := ⟨j,fun _ _ _ => le_rfl⟩
  obtain ⟨k,hk⟩ := (Low.const 6000000).mul (((Low.const 8).mul hlow).pow 6)
  refine ⟨k,fun D => ?_⟩
  have hn := bitSpan_gt_one D.q
  have hY := (radix_rate tuning).pos _ hn
  exact (compute_estimate (by unfold overhead; positivity) hY (hj D)).trans
    (Nat.mul_le_mul (hk 0 _ hn) (Nat.pow_le_pow_left (Admissible.grouped_bounds
      (selector D.presentation.p) (bitSpan D.q)).1 _))

end ECSolve.Uniformizer
