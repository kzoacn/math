import ECSolve.PaperSpherePrimary
import ECSolve.PaperSphereLiftExecute

namespace ECSolve.FineDigits.Sphere
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT StackVM Normalize

theorem fallback_steps :
    ∃ (scan : Machine) (k : ℕ), ∀ (T : CurveInput), ¬ ready T →
      scan.step^[overhead k (bitSpan T.q)] (some scan.start,io T.word.bits []) =
        (none,io (encode (projectedAnswer T)).bits []) := by
  let p := fun T => ¬ready T
  let X := fun i : Subtype p => i.val.word
  have hs : Small X (fun i => oddModulus i.val) := by
    obtain ⟨q,hq⟩ := Filter.eventually_atTop.1 eventually_ready
    apply (Small.const X (2*(q+1))).mono
    intro i
    have hl : i.val.q < q := lt_of_not_ge fun h => i.property (hq _ h i.val rfl)
    exact (oddModulus_le _).trans (by omega)
  have hp := projected_pt.restrict p
  have hprog : P X (fun i => projectedAnswer i.val) :=
    (Bounds.scan_program hp.fst hp.snd hs).congr (fun i => Bounds.finiteScan_eq (projected_ready i.val))
  obtain ⟨scan,d,hd⟩ := hprog.bitSteps
  have hs' : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs'.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  obtain ⟨k,hk⟩ := (((Low.const 84).mul hn).add (Low.const 48)).pow d
  refine ⟨scan,k,fun T ht => ?_⟩
  have h := hd ⟨T,ht⟩
  dsimp only [X] at h
  refine steps_mono h (le_trans ?_ (hk 0 _ (bitSpan_gt_one _)))
  apply Nat.pow_le_pow_left
  have hq := Nat.size_le_size (Nat.le_pow_clog (by decide : 1 < 2) T.q)
  rw [Nat.size_pow] at hq
  have hbits := T.bits_le
  unfold bitSpan
  omega
end ECSolve.FineDigits.Sphere
