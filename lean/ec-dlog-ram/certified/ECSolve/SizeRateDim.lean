import ECSolve.SizeRateThreshold

/-!
# Integer dimension choices with rational squared tuning

A single ceiling is applied to the square root after multiplying
the numerator and denominator by the tuning parameters. This keeps
the additive error below one for every fixed pair of parameters.
-/

namespace ECSolve.SizeRate

open Real Filter ECIdentity.Rate ECSolve.TraceCRT.BinaryPT

def tunedDim (u v n : ℕ) := ceilSqrt (ceilQuot (u*n) (v*Nat.clog 2 n))

theorem tunedDim_eq (u v n : ℕ) :
    tunedDim u v n = ⌈√((u:ℝ)/v) * raw n⌉₊ := by
  rw [tunedDim, ceilQuot_eq, ceilSqrt_natCeil, Nat.cast_mul, Nat.cast_mul, raw,
    ← div_mul_div_comm, sqrt_mul (by positivity)]

theorem tunedDim_tuning {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Tuning (tunedDim u v) √((u:ℝ)/v) := by
  rw [funext (tunedDim_eq u v)]
  exact ceiling_tuning (by positivity)

theorem tunedDim_pos {u v n : ℕ} (hu : 0 < u) (hv : 0 < v) (hn : 1 < n) :
    0 < tunedDim u v n :=
  (tunedDim_tuning hu hv).dim_pos hn

theorem tunedDim_le (u v n : ℕ) : tunedDim u v n ≤ u*n :=
  ceilSqrt_le_iff.mpr ((ceilQuot_le _ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))

theorem tunedDim_one (n : ℕ) : tunedDim 1 1 n = dim n := by
  rw [tunedDim_eq, Nat.cast_one, div_one, sqrt_one, one_mul, dim]

theorem tunedDim_sqrt_two : Tuning (tunedDim 2 1) √2 := by
  simpa using tunedDim_tuning (by decide : 0 < 2) (by decide : 0 < 1)

theorem tunedDim_six : Tuning (tunedDim 36 1) 6 := by
  have h : √(36:ℝ) = 6 := by
    rw [show (36:ℝ) = 6^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h' := tunedDim_tuning (by decide : 0 < 36) (by decide : 0 < 1)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at h'
  rwa [h] at h'

variable {I : Type} {X : I → Tree} {n : I → ℕ}

theorem tunedDim_program (u v : ℕ) (hn : P X n) :
    P X (fun i => tunedDim u v (n i)) :=
  (((P.const X u).nmul hn).ceilQuot ((P.const X v).nmul hn.clog_two)).ceilSqrt

theorem tunedDim_small (u v : ℕ) (hn : Small X n) :
    Small X (fun i => tunedDim u v (n i)) :=
  ((Small.const X u).mul hn).mono fun _ => tunedDim_le u v _

theorem tunedDim_sized (u v : ℕ) (hn : Bounds.Sized X n) :
    Bounds.Sized X (fun i => tunedDim u v (n i)) :=
  ⟨tunedDim_program u v hn.program, tunedDim_small u v hn.small⟩

theorem tuned_pool_rate {d : ℕ → ℕ} {t : ℝ} (h : Tuning d t) :
    ScaleRate (fun n => Bounds.poolSize (oddBase n (d n)) (d n)) (18/t) :=
  retag (tuned h).pool (div_eq_mul_inv _ _).symm

end ECSolve.SizeRate
