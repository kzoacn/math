import ECSolve.DegreeRecover
import ECSolve.ProjectRead
import ECSolve.QuotientLinear

/-!
# Finite numerator and denominator reconstruction

The input consists of ordinate rows, one prefix row per sign vector,
and the destination ordinates. Each row starts with the constant
coefficient. The output is one field element.
-/

namespace ECSolve.Degree.System

open PowerSeries
open ECIdentity.Uniqueness (cut)
open ECSolve.TraceRead.Dense (decode)

variable {ι K : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

/-- Construct the matrix, solve once, then read only the numerator
coordinates. The input rows have already been tabulated. -/
def evaluate (s : List ι) (k : ℕ) (y₀ : ι → K) (U : ι → Bool → List K)
    (u : (ι → Bool) → List K) : K :=
  let M := fun (i : Row ι k) (j : Col ι k) => (Project.entry s y₀ U u i j).val
  let x := QuotientLinear.result M rhs (rowList s k) (colList s k)
  (Project.read s y₀ x.read).val

variable {s : List ι} {k : ℕ} {y₀ : ι → K} {Y : ι → Bool → K⟦X⟧}
    {L N : ι → Polynomial K} {f : Project.Ring ι K}

theorem evaluate_correct (hs : Project.Layout s) (h : Project.Valid y₀ Y L N)
    (hf : Recoverable y₀ Y k f) {U : ι → Bool → List K} {u : (ι → Bool) → List K}
    (hU : ∀ i b, cut K (2*k) (decode (U i b) : K⟦X⟧) = cut K (2*k) (Y i b))
    (hu : ∀ ε, cut K (2*k) (decode (u ε) : K⟦X⟧) = cut K (2*k) (f.2 ε)) :
    evaluate s k y₀ U u = f.1 := by
  have he : (fun (i : Row ι k) (j : Col ι k) => (Project.entry s y₀ U u i j).val) =
      matrix y₀ Y f.2 := funext fun i => funext fun j => Project.entry_eq hs y₀ hU hu i j
  unfold evaluate
  rw [he, Project.read_eq hs]
  exact correct h hf (QuotientLinear.solve_correct (matrix y₀ Y f.2) rhs
    (rowList s k) (colList s k) (row_mem hs) (col_mem hs) (consistent h hf))

end ECSolve.Degree.System
