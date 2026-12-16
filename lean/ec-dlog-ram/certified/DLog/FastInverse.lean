/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/FastInverse.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.FastMatrix

/-!
# Cofactors and inverses by elimination

An inverse uses one elimination for the determinant and, when the
determinant is nonzero, one per signed minor. This is at most `1 + n²`
eliminations of order at most `n`. Integer matrices are embedded into
the rationals, with exact integer results recovered by taking normalized
numerators.

A Lean matrix is a function of two indices. The workers return vectors
so the compiler materializes their results before any index lookup.
-/

namespace DLog.FastMatrix

variable {n : ℕ}

private abbrev Table (n : ℕ) := Vector (Vector ℚ n) n

@[noinline] private def store (M : Matrix (Fin n) (Fin n) ℚ) : Table n :=
  Vector.ofFn fun i => Vector.ofFn (M i)

private def readTable (T : Table n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => (T.get i).get j

private theorem read_store (M : Matrix (Fin n) (Fin n) ℚ) : readTable (store M) = M := by
  ext i j
  simp [store, readTable]

@[noinline] private def cofactors : {n : ℕ} → Matrix (Fin n) (Fin n) ℚ → Table n
  | 0, _ => store 0
  | _ + 1, M =>
    let A := tabulate M
    store (Matrix.of fun i j =>
      (-1 : ℚ) ^ (j.val + i.val) * det (A.submatrix j.succAbove i.succAbove))

/-- Compute the transpose of the cofactor matrix. Entry `(i,j)` omits
row `j` and column `i`. The minor of a one-by-one matrix is empty. -/
@[macro_inline] def adjugate (M : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  readTable (cofactors M)

theorem adjugate_eq (M : Matrix (Fin n) (Fin n) ℚ) : adjugate M = M.adjugate := by
  cases n with
  | zero => rw [adjugate, cofactors, read_store, Matrix.adjugate_fin_zero]
  | succ n =>
    ext i j
    rw [adjugate, cofactors, tabulate_eq, read_store, Matrix.of_apply, det_eq,
      Matrix.adjugate_fin_succ_eq_det_submatrix]

@[noinline] private def inverseTable (M : Matrix (Fin n) (Fin n) ℚ) : Table n :=
  let A := tabulate M
  let d := det A
  if d = 0 then store 0 else store (d⁻¹ • adjugate A)

/-- Use the same total inverse as Mathlib. A singular matrix returns
the zero matrix without computing any minors. -/
@[macro_inline] def inverse (M : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  readTable (inverseTable M)

theorem inverse_eq (M : Matrix (Fin n) (Fin n) ℚ) : inverse M = M⁻¹ := by
  simp only [inverse, inverseTable, tabulate_eq, det_eq, adjugate_eq, Matrix.inv_def,
    Ring.inverse_eq_inv]
  split
  · rename_i h
    rw [h, inv_zero, zero_smul, read_store]
  · rw [read_store]

/-- Exact determinant over the integers, computed by rational elimination. -/
def integerDet (M : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  (det ((Int.castRingHom ℚ).mapMatrix M)).num

theorem integerDet_eq (M : Matrix (Fin n) (Fin n) ℤ) : integerDet M = M.det := by
  rw [integerDet, det_eq, ← RingHom.map_det, Int.coe_castRingHom, Rat.num_intCast]

/-- Exact integer signed minors, including those of a singular matrix. -/
@[macro_inline] def integerAdjugate (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  (adjugate ((Int.castRingHom ℚ).mapMatrix M)).map Rat.num

theorem integerAdjugate_eq (M : Matrix (Fin n) (Fin n) ℤ) :
    integerAdjugate M = M.adjugate := by
  rw [integerAdjugate, adjugate_eq, ← RingHom.map_adjugate]
  ext i j
  simp [RingHom.mapMatrix_apply]

end DLog.FastMatrix
