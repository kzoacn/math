/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/HKZFirst.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.ReductionSpec

/-!
# Confirming an already reduced Gram matrix

For an HKZ basis every shortest-vector search keeps the leading column.
The confirmation pass therefore returns the identity. We count its search
nodes across the successive projected suffixes.
-/

namespace DLog.ReductionSpec

open Matrix DLog.Triangular DLog.Segment DLog.SizeReduction
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.GramShortest (normSq first search)

variable {n : ℕ}

private theorem back_cast {d k m : ℕ} (e : d = k + m) (R : Mat d) (i j : Fin m) :
    back k m (e ▸ R) i j = R ((Fin.natAdd k i).cast e.symm) ((Fin.natAdd k j).cast e.symm) := by
  subst d
  rfl

theorem projected_first {R : Mat (n + 1)} (hk : ProjectedShortest R) :
    MinLength R (R 0 0) := by
  let e := (Nat.zero_add (n + 1)).symm
  have he : back 0 (n + 1) (e ▸ R) = R := by
    ext i j
    rw [back_cast]
    congr 1 <;> apply Fin.ext <;> simp
  have h := hk 0 (n + 1) e 0 rfl
  dsimp only at h
  rwa [he] at h

theorem Reduced.head {G : QMat n} (h : Reduced G) : Head G := by
  intro z hz
  cases n with
  | zero => exact (hz (Subsingleton.elim _ _)).elim
  | succ n =>
    obtain ⟨R, hp, hg, hk, _⟩ := h
    rw [GramShortest.normSq_first, ← Rat.cast_le (K := ℝ), QuasiNodes.gram_zero hp hg,
      GramShortest.normSq_cast hg, SplitGeometry.squared, dotProduct]
    simpa only [sq] using projected_first hk z hz

end DLog.ReductionSpec
