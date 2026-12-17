/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/Realization.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.HKZOracle

/-! # Unimodular changes of a prefix -/

namespace DLog.Realization

open Matrix DLog.Triangular DLog.Segment

variable {n m : ℕ}

variable {K : Type} [CommRing K]

def pack (P : Matrix (Fin n) (Fin n) K) (X : Matrix (Fin n) (Fin m) K)
    (Q : Matrix (Fin m) (Fin m) K) : Matrix (Fin (n + m)) (Fin (n + m)) K :=
  (fromBlocks P X 0 Q).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

def extend (m : ℕ) (M : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + m)) (Fin (n + m)) K := pack M 0 1

theorem extend_unit {M : ZMat n} (hm : IsUnit M) (m : ℕ) : IsUnit (extend m M) := by
  rw [isUnit_iff_isUnit_det, extend, pack, det_submatrix_equiv_self, det_fromBlocks_zero₂₁,
    det_one, mul_one]
  exact (isUnit_iff_isUnit_det _).mp hm

end DLog.Realization
