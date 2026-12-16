/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/ReductionSpec.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.ExactReduction
import DLog.QuasiNodes
import DLog.KannanBound

/-!
# Interfaces for checking the internal Kannan reduction

The predicates concern exact rational Gram matrices. They contain no
assumptions about the cost of the corresponding operations.
-/

namespace DLog.ReductionSpec

open Matrix DLog.Triangular DLog.Segment DLog.SizeReduction
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.GramShortest (normSq first search)

variable {n : ℕ}

/-- Shortest first vector. -/
def Head (G : QMat n) : Prop :=
  ∀ z : Z n, z ≠ 0 → normSq G (first n) ≤ normSq G z

/-- Full size-reduced HKZ result. -/
def Reduced (G : QMat n) : Prop :=
  ∃ R : Mat n, Positive R ∧ castMatrix G = Rᵀ * R ∧ ProjectedShortest R ∧ SizeReduced R

/-- Size reduction and all projected minima beyond the first. -/
def Tail (G : QMat (n + 1)) : Prop :=
  ∃ R : Mat (n + 1), Positive R ∧ castMatrix G = Rᵀ * R ∧
    ProjectedShortest (HKZ.tailBlock R) ∧ SizeReduced R

/-- Lower-dimensional reduction call interface. -/
def Correct (red : QMat n → Kannan.Step n) : Prop :=
  ∀ G, Valid G → (red G).finished = true ∧ IsUnit (red G).matrix ∧
    Reduced (change G (red G).matrix)

/-- The first-column guarantee needed at the start of a reduction. -/
def Initial : Prop :=
  ∀ {n : ℕ} (G : QMat n), Valid G → ∀ z : Z n, z ≠ 0 →
    normSq (change G (RationalLLL.lll G)) (first n) ≤ (2 : ℚ) ^ n * normSq G z

/-- LLL never exchanges a shortest first vector. -/
def Preserves : Prop :=
  ∀ {n : ℕ} (G : QMat n), Valid G → Head G → Head (change G (RationalLLL.lll G))

/-- The rank-two routine yields a size-reduced HKZ basis. -/
def Planar : Prop :=
  ∀ G : QMat 2, Valid G → Reduced (change G (RationalLLL.gauss G))

def minimumSq (G : QMat n) : ℚ := normSq G (search G)

/-- A comparison quantity, only used in proofs. -/
noncomputable def ratio (G : QMat (n + 1)) : ℝ :=
  Real.sqrt ((G 0 0 : ℝ) / (minimumSq G : ℝ))

/-- The exact action at the failing branch in Kannan.improve. -/
def pair (G : QMat (n+3)) : ZMat (n+3) :=
  let f := Fin.castLE (show 2 ≤ n+3 by omega)
  GramMatrix.onPrefix (n+3) (RationalLLL.gauss (G.submatrix f f))

theorem pair_unit (G : QMat (n+3)) : IsUnit (pair G) :=
  Kannan.onPrefix_unit (RationalLLL.gauss_isUnit _) (by omega)

theorem Reduced.valid {G : QMat n} (h : Reduced G) : Valid G := by
  obtain ⟨R, hp, hg, _⟩ := h
  exact ⟨R, hp.det_pos.ne', hg⟩

theorem Tail.valid {G : QMat (n+1)} (h : Tail G) : Valid G := by
  obtain ⟨R, hp, hg, _⟩ := h
  exact ⟨R, hp.det_pos.ne', hg⟩

end DLog.ReductionSpec
