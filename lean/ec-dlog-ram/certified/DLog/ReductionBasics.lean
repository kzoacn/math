/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/ReductionBasics.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.HKZFirst

/-! # Invariance of rational minima and first-vector ratios -/

namespace DLog.ReductionSpec

open Matrix DLog.Triangular
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.GramShortest (normSq first search)

variable {n : ℕ}

/-- Conjugation composes in the same order as column basis changes. -/
theorem change_mul (G : QMat n) (M N : ZMat n) :
    change G (M*N) = change (change G M) N := by
  simp only [change, FastMatrix.tabulate_eq, ← RingHom.mapMatrix_apply, map_mul,
    transpose_mul, Matrix.mul_assoc]

theorem change_one (G : QMat n) : change G 1 = G := by
  simp only [change, FastMatrix.tabulate_eq, ← RingHom.mapMatrix_apply, map_one,
    transpose_one, Matrix.one_mul, Matrix.mul_one]

theorem normSq_change (G : QMat n) (M : ZMat n) (z : Z n) :
    normSq (change G M) z = normSq G (M *ᵥ z) := by
  have he : (fun i => ((M *ᵥ z) i : ℚ)) =
      M.map (Int.castRingHom ℚ) *ᵥ (fun i => (z i : ℚ)) :=
    funext ((Int.castRingHom ℚ).map_mulVec M z)
  simp only [normSq, change, FastMatrix.tabulate_eq, he, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]

theorem minimumSq_pos {G : QMat n} (hg : Valid G) (hn : 0 < n) :
    0 < minimumSq G :=
  GramShortest.normSq_pos hg (GramShortest.search_spec hg hn).1

theorem minimumSq_le {G : QMat n} (hg : Valid G) (hn : 0 < n) (z : Z n) (hz : z ≠ 0) :
    minimumSq G ≤ normSq G z :=
  (GramShortest.search_spec hg hn).2 z hz

theorem minimumSq_change_le {G : QMat n} (hg : Valid G) (hn : 0 < n)
    {M : ZMat n} (hm : IsUnit M) : minimumSq G ≤ minimumSq (change G M) := by
  have hnz := (GramShortest.search_spec (hg.change hm) hn).1
  unfold minimumSq
  rw [normSq_change]
  exact minimumSq_le hg hn _ (fun e => hnz
    (mulVec_injective_of_isUnit hm (e.trans (mulVec_zero M).symm)))

theorem minimumSq_change {G : QMat n} (hg : Valid G) (hn : 0 < n)
    {M : ZMat n} (hm : IsUnit M) : minimumSq (change G M) = minimumSq G := by
  refine le_antisymm ?_ (minimumSq_change_le hg hn hm)
  obtain ⟨N, hN⟩ := isUnit_iff_exists_inv.mp hm
  have hnu : IsUnit N := isUnit_iff_exists_inv.mpr ⟨M, mul_eq_one_comm.mp hN⟩
  simpa only [← change_mul, hN, change_one] using minimumSq_change_le (hg.change hm) hn hnu

theorem Head.minimumSq {G : QMat (n+1)} (hg : Valid G) (h : Head G) :
    minimumSq G = G 0 0 := by
  rw [ReductionSpec.minimumSq, (GramShortest.search_eq_first_iff hg (Nat.succ_pos n)).mpr h,
    GramShortest.normSq_first]

theorem one_le_ratio {G : QMat (n+1)} (hg : Valid G) : 1 ≤ ratio G := by
  have h₀ := minimumSq_pos hg (Nat.succ_pos n)
  have h₁ := minimumSq_le hg (Nat.succ_pos n) _ (GramShortest.first_ne_zero (Nat.succ_pos n))
  rw [GramShortest.normSq_first] at h₁
  exact Real.one_le_sqrt.mpr ((one_le_div (by exact_mod_cast h₀)).mpr (by exact_mod_cast h₁))

end DLog.ReductionSpec
