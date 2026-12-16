import DLog.GramMatrix
import ThetaSize
import Mathlib.Analysis.Matrix.Order

/-!
# Triangular row certificates for rational Gram reduction

The reduction uses upper triangular column bases indexed by `Fin r`.
The theta recursion uses lower triangular row bases with natural indices.
Transposition and extension by zero preserve all projected minima.
-/

namespace ECSolve.HKZ

open Matrix BinaryEC.ThetaBox BinaryEC.Enumeration
open DLog.Triangular (Mat Positive point back)
open DLog.RationalGeometry (castMatrix)
open DLog.Segment (ProjectedShortest)

variable {r : ℕ}

open scoped MatrixOrder in
/-- Positive definiteness gives the full-rank real Gram factor required in
the correctness and node-count theorems. This factor is used in proofs only. -/
theorem valid_of_definite {G : Matrix (Fin r) (Fin r) ℚ}
    (hs : (castMatrix G)ᵀ = castMatrix G) (hp : Definite (castMatrix G)) :
    DLog.GramMatrix.Valid G := by
  have h : (castMatrix G).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hs
    · intro x hx
      rw [star_trivial]
      exact hp x hx
  obtain ⟨F, hF⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hF
  refine ⟨F, ?_, hF⟩
  have hd := h.det_pos.ne'
  rw [hF, det_mul, det_transpose] at hd
  exact left_ne_zero_of_mul hd

/-- Row presentation of a column basis. Values outside the rank are zero. -/
noncomputable def asRows (R : Mat r) (i j : ℕ) : ℝ :=
  if hi : i < r then
    if hj : j < r then R ⟨j, hj⟩ ⟨i, hi⟩ else 0
  else 0

theorem asRows_apply (R : Mat r) {i j : ℕ} (hi : i < r) (hj : j < r) :
    asRows R i j = R ⟨j, hj⟩ ⟨i, hi⟩ := by
  rw [asRows, dif_pos hi, dif_pos hj]

theorem rows_asRows (R : Mat r) : rows (asRows R) r = Rᵀ := by
  ext i j
  exact asRows_apply R i.isLt j.isLt

theorem asRows_size {R : Mat r} (hs : DLog.SizeReduction.SizeReduced R) :
    SizeReduced r (asRows R) := by
  intro i hi j hj
  rw [asRows_apply R hi (hj.trans hi), asRows_apply R (hj.trans hi) (hj.trans hi)]
  exact hs hj

private theorem projectedSq_eq (a d : ℕ) (R : Mat (a+d)) (z : ℕ → ℤ) :
    projectedSq (asRows R) a (a+d) z =
      ∑ j, (point (back a d R) (fun i => z (a+i.val)) j)^2 := by
  rw [projectedSq, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
  congr 1
  unfold point Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [asRows_apply R (Nat.add_lt_add_left i.isLt a) (Nat.add_lt_add_left j.isLt a), mul_comm]
  rfl

/-- The suffix on indices in `[a,r)` is the projection past the first
`a` columns. All indices in the suffix are retained, including its first. -/
theorem asRows_hkz {R : Mat r} (hr : Positive R) (hk : ProjectedShortest R) :
    HKZRows r (asRows R) := by
  constructor
  · intro i j hij hj
    rw [asRows_apply R (hij.trans hj) hj]
    exact hr.upper hij
  · intro i hi
    rw [asRows_apply R hi hi]
    exact hr.diag _
  · intro a ha z hz
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha.le
    have hd : 0 < d := by omega
    have hn : (fun i : Fin d => z (a+i.val)) ≠ 0 := by
      obtain ⟨i, hi, hzi⟩ := hz
      obtain ⟨hai, hir⟩ := Finset.mem_Ico.mp hi
      intro he
      have e : z (a+(i-a)) = 0 := congrFun he ⟨i-a, by omega⟩
      exact hzi (by rwa [Nat.add_sub_of_le hai] at e)
    rw [projectedSq_eq, asRows_apply R ha ha]
    exact hk a d rfl ⟨0, hd⟩ rfl _ hn

end ECSolve.HKZ
