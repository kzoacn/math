import ECSolve.HKZInverse
import ECSolve.HKZRows
import DLog.MeasuredReduction

/-!
# Exact rational HKZ reduction for the theta algorithm

The executable routine returns the unimodular integer change of basis
and a count from the same traversal. It charges each recursive reduction
call and each node of the internal shortest-vector searches once. The
bound on this count leaves the bit cost of the arithmetic separate.
-/

namespace ECSolve.HKZ

open Matrix BinaryEC.ThetaBox BinaryEC.Enumeration

/-- Simultaneously compute the change of basis and the number of
reduction calls plus visited enumeration nodes. -/
def run (r : ℕ) (G : Matrix (Fin r) (Fin r) ℚ) :
    Matrix (Fin r) (Fin r) ℤ × ℕ :=
  let result := DLog.MeasuredReduction.reduce r G
  (result.1.matrix, result.2)

/-- The integer matrix acting on columns of the input basis. -/
def reduce (r : ℕ) (G : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin r) (Fin r) ℤ :=
  (run r G).1

/-- Reduction calls and enumeration nodes reported by the traversal. -/
def cost (r : ℕ) (G : Matrix (Fin r) (Fin r) ℚ) : ℕ :=
  (run r G).2

theorem run_eq (r : ℕ) (G : Matrix (Fin r) (Fin r) ℚ) :
    run r G = ((DLog.Kannan.reduce r G).matrix, DLog.ReductionSpec.cost r G) := by
  rw [run, DLog.MeasuredReduction.reduce_eq]

theorem cost_le (r : ℕ) (G : Matrix (Fin r) (Fin r) ℚ)
    (hs : (G.map (fun x => (x : ℝ)))ᵀ = G.map (fun x => (x : ℝ)))
    (hp : Definite (G.map (fun x => (x : ℝ)))) :
    (cost r G : ℝ) ≤ 32 ^ r * Real.sqrt r ^ r := by
  rw [cost, run_eq]
  exact DLog.ReductionSpec.cost_le (valid_of_definite hs hp)

/-- Correctness in every rank including zero. The Gram matrix of the
returned basis has a size-reduced row presentation with a shortest
vector in every projected suffix. -/
theorem reduce_spec (r : ℕ) (G : Matrix (Fin r) (Fin r) ℚ)
    (hs : (G.map (fun x => (x : ℝ)))ᵀ = G.map (fun x => (x : ℝ)))
    (hp : Definite (G.map (fun x => (x : ℝ)))) :
    IsUnit (reduce r G).det ∧
      ∃ A : ℕ → ℕ → ℝ, HKZRows r A ∧ SizeReduced r A ∧
        congruence (G.map (fun x => (x : ℝ))) (reduce r G) = rows A r * (rows A r)ᵀ := by
  obtain ⟨_, hu, R, hr, he, hk, hsize⟩ :=
    DLog.ReductionSpec.reduce_correct r G (valid_of_definite hs hp)
  rw [reduce, run_eq]
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mp hu, asRows R, asRows_hkz hr hk,
    asRows_size hsize, ?_⟩
  rw [rows_asRows, transpose_transpose]
  rw [DLog.GramMatrix.cast_change] at he
  exact he

end ECSolve.HKZ
