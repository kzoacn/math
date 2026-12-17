/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/Triangular.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.License
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Positivity

/-!
# Orthogonal triangularization of a real basis

The code uses column vectors, so that a positive QR factor is upper triangular.
-/

noncomputable section

namespace DLog.Triangular

open Matrix

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Z (n : ℕ) := Fin n → ℤ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

/-- An upper triangular basis in orthonormal coordinates. -/
structure Positive (A : Mat n) : Prop where
  upper : A.BlockTriangular id
  diag : ∀ i, 0 < A i i

theorem Positive.det_pos {A : Mat n} (h : Positive A) : 0 < A.det := by
  rw [det_of_upperTriangular h.upper]
  exact Finset.prod_pos fun i _ => h.diag i

def point (A : Mat n) (z : Z n) : V n := A *ᵥ (fun i => (z i : ℝ))

section QR

open InnerProductSpace Module
open scoped RealInnerProductSpace

private theorem gs_diag_nonneg (f : Fin n → EuclideanSpace ℝ (Fin n))
    (hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n)) (i : Fin n) :
    0 ≤ ⟪gramSchmidtOrthonormalBasis hd f i, f i⟫ := by
  by_cases hi : gramSchmidtNormed ℝ f i = 0
  · rw [inner_gramSchmidtOrthonormalBasis_eq_zero hd hi]
  rw [gramSchmidtOrthonormalBasis_apply hd hi, gramSchmidtNormed, real_inner_smul_left,
    gramSchmidt_def'' ℝ f i, inner_add_right, real_inner_self_eq_norm_sq, inner_sum]
  rw [Finset.sum_eq_zero]
  · change 0 ≤ ‖gramSchmidt ℝ f i‖⁻¹ * (‖gramSchmidt ℝ f i‖ ^ 2 + 0)
    positivity
  · intro j hj
    rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.mp hj).ne', mul_zero]

private theorem abs_det_orthogonal {U : Mat n} (hu : Uᵀ * U = 1) : |U.det| = 1 := by
  have hdet := congrArg Matrix.det hu
  rw [det_mul, det_transpose, det_one] at hdet
  simpa only [abs_one] using (abs_eq_iff_mul_self_eq (a := U.det) (b := 1)).mpr
    (by rw [hdet, one_mul])

/-- Rotate the columns of any nonsingular matrix into ordered
Gram–Schmidt coordinates. -/
theorem triangularize {A : Mat n} (ha : A.det ≠ 0) :
    ∃ U : Mat n, Uᵀ * U = 1 ∧ Positive (U * A) := by
  let f : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (A.col j)
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let b := gramSchmidtOrthonormalBasis hd f
  let U : Mat n := of (fun i j => b i j)
  have hu : U * Uᵀ = 1 := by
    ext i j
    rw [Matrix.one_apply, ← orthonormal_iff_ite.mp b.orthonormal i j]
    change _ = (b j).ofLp ⬝ᵥ star (b i).ofLp
    rw [star_trivial, dotProduct_comm]
    rfl
  have hu' : Uᵀ * U = 1 := mul_eq_one_comm.mp hu
  have hentry (i j) : (U * A) i j = ⟪b i, f j⟫ := by
    change _ = (f j).ofLp ⬝ᵥ star (b i).ofLp
    rw [star_trivial, dotProduct_comm]
    rfl
  have htri : (U * A).BlockTriangular id := by
    intro i j hij
    rw [hentry]
    exact gramSchmidtOrthonormalBasis_inv_triangular hd f hij
  have hdet : (U * A).det ≠ 0 := by
    rw [det_mul]
    have hu0 : U.det ≠ 0 := by
      intro h
      have := abs_det_orthogonal hu'
      simp [h] at this
    exact mul_ne_zero hu0 ha
  rw [det_of_upperTriangular htri, Finset.prod_ne_zero_iff] at hdet
  refine ⟨U, hu', htri, fun i => lt_of_le_of_ne ?_ (hdet i (Finset.mem_univ i)).symm⟩
  rw [hentry]
  exact gs_diag_nonneg f hd i

end QR

variable {m : ℕ}

/-- Prefix, suffix and cross blocks in ordered orthonormal coordinates. -/
def front (n m : ℕ) (R : Mat (n + m)) : Mat n :=
  R.submatrix (Fin.castAdd m) (Fin.castAdd m)

def back (n m : ℕ) (R : Mat (n + m)) : Mat m :=
  R.submatrix (Fin.natAdd n) (Fin.natAdd n)

theorem Positive.front_pos {R : Mat (n + m)} (h : Positive R) :
    Positive (front n m R) := by
  refine ⟨?_, fun i => h.diag _⟩
  intro i j hij
  exact h.upper (show Fin.castAdd m j < Fin.castAdd m i from hij)

theorem Positive.back_pos {R : Mat (n + m)} (h : Positive R) :
    Positive (back n m R) := by
  refine ⟨?_, fun i => h.diag _⟩
  intro i j hij
  exact h.upper ((Fin.natAdd_lt_natAdd_iff n).mpr hij)

def prefixGram (n m : ℕ) (F : Mat (n + m)) : Mat n :=
  front n m (Fᵀ * F)

theorem gram_front {U F : Mat (n + m)} (hu : Uᵀ * U = 1) (hr : Positive (U * F)) :
    prefixGram n m F = (front n m (U * F))ᵀ * front n m (U * F) := by
  have he : (U * F)ᵀ * (U * F) = Fᵀ * F := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hu, Matrix.one_mul]
  have hz (i : Fin m) (j : Fin n) : (U * F) (Fin.natAdd n i) (Fin.castAdd m j) = 0 := by
    apply hr.upper
    change j.val < n + i.val
    omega
  rw [prefixGram, ← he]
  ext i j
  change ((U * F)ᵀ * (U * F)) (Fin.castAdd m i) (Fin.castAdd m j) = _
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [transpose_apply, hz, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

end DLog.Triangular
