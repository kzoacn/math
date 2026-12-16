/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/FastMatrix.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.License
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Rat.Cast.Order

/-!
# A cached rational determinant by Gaussian elimination

At every nonempty stage scan the first column in row order. A nonzero
pivot gives one strictly smaller Schur complement. We store that matrix in
vectors before recursing, so later entry lookups do not repeat elimination.
-/

namespace DLog.FastMatrix

variable {n : ℕ} {α : Type*}

@[simp] theorem get_ofFn (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

/-- Store the entries of a function-valued matrix in two nested vectors.
Inlining before optimization keeps the vectors outside the entry lookup
when the result is bound locally or passed directly to the next stage. -/
@[macro_inline] def tabulate (M : Matrix (Fin n) (Fin n) α) : Matrix (Fin n) (Fin n) α :=
  let v := Vector.ofFn (fun i => Vector.ofFn (M i))
  Matrix.of fun i j => (v.get i).get j

@[simp] theorem tabulate_eq (M : Matrix (Fin n) (Fin n) α) : tabulate M = M := by
  ext i j
  simp [tabulate]

private abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

/-- Materialize one elimination multiplier for each remaining row. -/
@[noinline] private def factors (A : Square (n + 1)) : Vector ℚ n :=
  let a := A 0 0
  Vector.ofFn (fun i : Fin n => -(A i.succ 0 / a))

/-- Eliminate the first column using the stored row multipliers. -/
private def schur (A : Square (n + 1)) (c : Vector ℚ n) : Square n :=
  Matrix.of fun i j => A i.succ j.succ + c.get i * A 0 j.succ

private theorem det_schur (A : Square (n + 1)) (ha : A 0 0 ≠ 0) :
    A 0 0 * (schur A (factors A)).det = A.det := by
  let c := fun i : Fin (n + 1) => if i = 0 then 0 else -(A i 0 / A 0 0)
  let B : Square (n + 1) := Matrix.of fun i j => A i j + c i * A 0 j
  have hb : B.det = A.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ => rfl)
  have hz (i : Fin (n + 1)) (hi : i ≠ 0) : B i 0 = 0 := by
    simp [B, c, hi, div_mul_cancel₀ _ ha]
  have hs : B.submatrix Fin.succ Fin.succ = schur A (factors A) := by
    ext i j
    simp [B, c, schur, factors]
  rw [← hb, Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · rw [Fin.succAbove_zero, hs]
    simp [B, c]
  · intro i _ hi
    rw [hz i hi, mul_zero, zero_mul]
  · simp

private theorem det_pivot (M : Square (n + 1)) (i : Fin (n + 1)) (hi : M i 0 ≠ 0) :
    let A := M.submatrix (Equiv.swap 0 i) id
    (if i = 0 then A 0 0 else -A 0 0) * (schur A (factors A)).det = M.det := by
  let A := M.submatrix (Equiv.swap 0 i) id
  have ha : A 0 0 ≠ 0 := by simpa [A] using hi
  have hd := (det_schur A ha).trans (Matrix.det_permute (Equiv.swap 0 i) M)
  change (if i = 0 then A 0 0 else -A 0 0) * (schur A (factors A)).det = M.det
  by_cases h : i = 0
  · rw [if_pos h, hd, h]
    simp
  · rw [if_neg h, neg_mul, hd, Equiv.Perm.sign_swap (Ne.symm h)]
    simp

/-- The input is tabulated by the caller, including at the initial step. -/
private def eliminate : {n : ℕ} → Square n → ℚ
  | 0, _ => 1
  | n + 1, M =>
    match (List.finRange (n + 1)).find? (fun i => decide (M i 0 ≠ 0)) with
    | none => 0
    | some i =>
      let A := M.submatrix (Equiv.swap 0 i) id
      let pivot := A 0 0
      let c := factors A
      (if i = 0 then pivot else -pivot) * eliminate (tabulate (schur A c))

private theorem eliminate_eq (M : Square n) : eliminate M = M.det := by
  induction n with
  | zero => rw [eliminate, Matrix.det_fin_zero]
  | succ n ih =>
    rw [eliminate]
    split
    · rename_i h
      apply Eq.symm
      apply Matrix.det_eq_zero_of_column_eq_zero 0
      intro i
      simpa using List.find?_eq_none.mp h i (List.mem_finRange i)
    · rename_i i h
      have hi : M i 0 ≠ 0 := by simpa using List.find?_some h
      simp only [ih, tabulate_eq]
      exact det_pivot M i hi

/-- Deterministic elimination over the rationals, including singular and
zero-dimensional matrices. -/
def det (M : Matrix (Fin n) (Fin n) ℚ) : ℚ := eliminate (tabulate M)

theorem det_eq (M : Matrix (Fin n) (Fin n) ℚ) : det M = M.det := by
  rw [det, eliminate_eq, tabulate_eq]

end DLog.FastMatrix
