import ECSolve.PaperSphereDriverFront

namespace ECSolve.FineDigits.Sphere.DriverSetup
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT StackVM Normalize
open scoped Columns.Bits

def header (D : CurveInput) :=
  (preResult D, radix D, LiftedSearch.width D, prepared D)

theorem header_program : P CurveInput.word header :=
  (Count.annihilator_pt.pair projected_pt).pair
    (radix_program.pair (width_program.pair front_program))

theorem header_steps :
    ∃ (pre : Machine) (k : ℕ), ∀ T : CurveInput,
      pre.step^[overhead k (bitSpan T.q)] (some pre.start,io T.word.bits []) =
        (none,io (encode (header T)).bits []) := by
  obtain ⟨pre,a,ha⟩ := polynomial_steps header_program
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  obtain ⟨k,hk⟩ := (((Low.const 84).mul hn).add (Low.const 48)).pow a
  refine ⟨pre,k,fun T => steps_mono (ha T) (le_trans ?_ (hk 0 _ (bitSpan_gt_one _)))⟩
  apply Nat.pow_le_pow_left
  have hq := Nat.size_le_size (Nat.le_pow_clog (by decide : 1 < 2) T.q)
  rw [Nat.size_pow] at hq
  unfold bitSpan
  omega

end ECSolve.FineDigits.Sphere.DriverSetup
