/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/RationalGeometry.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.SplitGeometry
import DLog.FastInverse

/-! # Real interpretations of rational matrix operations -/

namespace DLog.RationalGeometry

open Matrix Triangular

abbrev QCols (d n : ℕ) := Matrix (Fin d) (Fin n) ℚ
abbrev QMat (d : ℕ) := QCols d d
abbrev QV (d : ℕ) := Fin d → ℚ

variable {d n m : ℕ}

noncomputable def castMatrix (M : QCols d n) : SplitGeometry.Cols d n :=
  M.map (Rat.cast : ℚ → ℝ)

noncomputable def castVec (x : QV d) : V d := fun i => (x i : ℝ)

/-- A rational expression for the inverse, including the singular convention. -/
@[macro_inline] def inverse (A : QMat d) : QMat d := FastMatrix.inverse A

theorem inverse_eq (A : QMat d) : inverse A = A⁻¹ := by
  exact FastMatrix.inverse_eq A

theorem cast_mul (A : QCols d n) (B : QCols n m) :
    castMatrix (A * B) = castMatrix A * castMatrix B := by
  ext i j
  exact RingHom.map_matrix_mul A B i j (Rat.castHom ℝ)

theorem cast_transpose (A : QCols d n) : castMatrix Aᵀ = (castMatrix A)ᵀ := rfl

theorem cast_det (A : QMat d) : (A.det : ℝ) = (castMatrix A).det :=
  (Rat.castHom ℝ).map_det A

theorem cast_inv (A : QMat d) : castMatrix A⁻¹ = (castMatrix A)⁻¹ := by
  have ha : castMatrix A.adjugate = (castMatrix A).adjugate :=
    (Rat.castHom ℝ).map_adjugate A
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
    ← cast_det, ← ha]
  ext i j
  simp [castMatrix]

theorem cast_inverse (A : QMat d) : castMatrix (inverse A) = (castMatrix A)⁻¹ := by
  rw [inverse_eq, cast_inv]

theorem cast_mulVec (A : QCols d n) (x : QV n) :
    castVec (A *ᵥ x) = castMatrix A *ᵥ castVec x :=
  funext ((Rat.castHom ℝ).map_mulVec A x)

theorem cast_dot (x y : QV d) :
    ((x ⬝ᵥ y : ℚ) : ℝ) = castVec x ⬝ᵥ castVec y :=
  (Rat.castHom ℝ).map_dotProduct x y

theorem cast_int (z : Z d) : castVec (fun i => (z i : ℚ)) = (fun i => (z i : ℝ)) := by
  funext i
  simp [castVec]

end DLog.RationalGeometry
