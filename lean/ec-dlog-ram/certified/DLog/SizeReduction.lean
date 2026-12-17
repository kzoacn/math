/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/SizeReduction.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import Mathlib.Algebra.Order.Round
import DLog.HKZOracle

/-!
# Size reduction in triangular coordinates

Process each column from bottom to top. The next shear subtracts the nearest
integer multiple of the current pivot column. Upper triangularity leaves the
entries already reduced unchanged.
-/

noncomputable section

namespace DLog.SizeReduction

open DLog.Triangular DLog.Segment DLog.Realization Matrix

variable {n : ℕ}

/-- Every Gram–Schmidt coefficient above the diagonal has absolute value
at most one half. -/
def SizeReduced (A : Mat n) : Prop :=
  ∀ ⦃i j : Fin n⦄, i < j → |A i j| ≤ A i i / 2

private def tailBlock (A : Mat (n + 1)) : Mat n := A.submatrix Fin.succ Fin.succ

private theorem tailBlock_positive {A : Mat (n + 1)} (ha : Positive A) :
    Positive (tailBlock A) :=
  ⟨fun {_ _} hij => ha.upper (Fin.succ_lt_succ_iff.mpr hij), fun i => ha.diag i.succ⟩

private def headSum (A : Mat (n + 1)) (z : Z n) : ℝ :=
  ∑ i, A 0 i.succ * (z i : ℝ)

/-- Coefficients of a reduced column in the original basis. -/
private def column : ∀ {n : ℕ}, Mat n → Fin n → Z n
  | 0, _, j => Fin.elim0 j
  | _ + 1, A, j =>
    Fin.cases (vecCons 1 0) (fun k =>
      let z := column (tailBlock A) k
      vecCons (-round (headSum A z / A 0 0)) z) j

/-- Explicit upper unitriangular change of columns by nearest-integer rounding. -/
def matrix (A : Mat n) (_ha : Positive A) : ZMat n := of fun i j => column A j i

private theorem round_bound {a : ℝ} (ha : 0 < a) (b : ℝ) :
    |a * ((-round (b / a) : ℤ) : ℝ) + b| ≤ a / 2 := by
  rw [Int.cast_neg, mul_neg, neg_add_eq_sub]
  have he : b - a * (round (b / a) : ℝ) = a * (b / a - round (b / a)) := by
    rw [mul_sub, mul_div_cancel₀ _ ha.ne']
  rw [he, abs_mul, abs_of_pos ha]
  exact (mul_le_mul_of_nonneg_left (abs_sub_round (b / a)) ha.le).trans_eq (by ring)

private theorem column_spec {A : Mat n} (ha : Positive A) (j : Fin n) :
    column A j j = 1 ∧ (∀ i, j < i → column A j i = 0) ∧
      ∀ i, i < j → |point A (column A j) i| ≤ A i i / 2 := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      rw [column, Fin.cases_zero]
      refine ⟨rfl, ?_, fun i hi => (Fin.not_lt_zero i hi).elim⟩
      intro i hi
      cases i using Fin.cases with
      | zero => exact (lt_irrefl _ hi).elim
      | succ i => rfl
    | succ j =>
      rw [column, Fin.cases_succ]
      obtain ⟨hd, hu, hs⟩ := ih (tailBlock_positive ha) j
      let z := column (tailBlock A) j
      let c := -round (headSum A z / A 0 0)
      refine ⟨hd, ?_, ?_⟩
      · intro i hi
        cases i using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hi).elim
        | succ i => exact hu i (Fin.succ_lt_succ_iff.mp hi)
      · intro i hi
        cases i using Fin.cases with
        | zero =>
          change |∑ t, A 0 t * ((vecCons c z t : ℤ) : ℝ)| ≤ _
          rw [Fin.sum_univ_succ]
          exact round_bound (ha.diag 0) (headSum A z)
        | succ i =>
          change |∑ t, A i.succ t * ((vecCons c z t : ℤ) : ℝ)| ≤ _
          have hzero : A i.succ 0 = 0 := ha.upper (Fin.succ_pos i)
          rw [Fin.sum_univ_succ, hzero, zero_mul, zero_add]
          exact hs i (Fin.succ_lt_succ_iff.mp hi)

private theorem unit_of_upper {M : ZMat n} (hu : M.BlockTriangular id) (hd : ∀ i, M i i = 1) :
    IsUnit M := by
  rw [isUnit_iff_isUnit_det, det_of_upperTriangular hu]
  simp [hd]

private theorem diag_mul {A : Mat n} (ha : Positive A) {M : ZMat n} (hu : M.BlockTriangular id)
    (hd : ∀ i, M i i = 1) (i : Fin n) : (A * castMat M) i i = A i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [castMat, hd]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [ha.upper h, zero_mul]
    · simp [castMat, hu h]
  · simp

private theorem minLength_mul {A : Mat n} {a : ℝ} (h : MinLength A a)
    {M : ZMat n} (hm : IsUnit M) : MinLength (A * castMat M) a := by
  intro z hz
  have hne : M *ᵥ z ≠ 0 := fun e =>
    hz (mulVec_injective_of_isUnit hm (e.trans (mulVec_zero M).symm))
  have he : (fun i => ((M *ᵥ z) i : ℝ)) = castMat M *ᵥ (fun i => (z i : ℝ)) :=
    funext ((Int.castRingHom ℝ).map_mulVec M z)
  have hp : point (A * castMat M) z = point A (M *ᵥ z) := by
    simp only [point, he, ← mulVec_mulVec]
  rw [hp]
  exact h _ hne

/-- On each projected suffix, an upper unitriangular integral change of
basis restricts to an upper unitriangular change with the same diagonal. -/
theorem projected_mul {A : Mat n} (ha : Positive A) {M : ZMat n}
    (hu : M.BlockTriangular id) (hd : ∀ i, M i i = 1) (hk : ProjectedShortest A) :
    ProjectedShortest (A * castMat M) := by
  intro k d e i hi
  subst n
  dsimp only
  let N := M.submatrix (Fin.natAdd k) (Fin.natAdd k)
  have hn : IsUnit N := unit_of_upper
    (fun {_ _} h => hu ((Fin.natAdd_lt_natAdd_iff k).mpr h)) (fun j => hd (Fin.natAdd k j))
  have hmul : back k d (A * castMat M) = back k d A * castMat N := by
    ext r s
    have hz (j : Fin k) : A (Fin.natAdd k r) (Fin.castAdd d j) = 0 := by
      apply ha.upper
      change j.val < k + r.val
      omega
    rw [back, submatrix_apply, Matrix.mul_apply, Fin.sum_univ_add]
    simp only [hz, zero_mul, Finset.sum_const_zero, zero_add]
    rfl
  have hdiag : back k d (A * castMat M) i i = back k d A i i :=
    diag_mul ha hu hd (Fin.natAdd k i)
  rw [hdiag, hmul]
  exact minLength_mul (hk k d rfl i hi) hn

/-- The rounding matrix is integral unimodular. It preserves all diagonal
lengths and the projected shortest-vector property while reducing the sizes. -/
theorem matrix_spec (A : Mat n) (ha : Positive A) :
    IsUnit (matrix A ha) ∧ (matrix A ha).BlockTriangular id ∧ (∀ i, matrix A ha i i = 1) ∧
      Positive (A * castMat (matrix A ha)) ∧ (∀ i, (A * castMat (matrix A ha)) i i = A i i) ∧
      SizeReduced (A * castMat (matrix A ha)) ∧
      (ProjectedShortest A → ProjectedShortest (A * castMat (matrix A ha))) := by
  have hu : (matrix A ha).BlockTriangular id := fun {i j} h => (column_spec ha j).2.1 i h
  have hd : ∀ i, matrix A ha i i = 1 := fun i => (column_spec ha i).1
  have he := diag_mul ha hu hd
  have hp : Positive (A * castMat (matrix A ha)) :=
    ⟨ha.upper.mul (hu.map (Int.castRingHom ℝ)), fun i => by rw [he]; exact ha.diag i⟩
  refine ⟨unit_of_upper hu hd, hu, hd, hp, he, ?_, projected_mul ha hu hd⟩
  intro i j hij
  rw [he]
  exact (column_spec ha j).2.2 i hij

end DLog.SizeReduction
