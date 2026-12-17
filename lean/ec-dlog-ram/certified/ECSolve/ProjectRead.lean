import ECSolve.ProjectMatrix
import ECSolve.DegreeOrder

/-!
# Reading the value from a normalized solution

The final pass uses the numerator half of the solution and the prescribed
ordinates at the destination. Terms use the same order as the matrix.
-/

namespace ECSolve.Project
open TraceRead
open Degree.System (Col Term terms terms_length terms_sum)

variable {ι K : Type*} [Field K] [DecidableEq ι] {k : ℕ} {s : List ι}

def accumulate (s : List ι) (y : ι → Run K) (x : Col ι k → Run K) :
    List (Term ι k) → Run K
  | [] => ⟨0,3⟩
  | a :: as =>
    let z := destination s y a
    let c := x (false,a)
    let r := accumulate s y x as
    ⟨z.val*c.val+r.val,z.cost+c.cost+r.cost+9⟩

theorem accumulate_eq (hs : Layout s) (y : ι → Run K) (x : Col ι k → Run K)
    (as : List (Term ι k)) :
    (accumulate s y x as).val =
      (as.map fun a => Degree.System.term 1 (fun i => (y i).val) a * (x (false,a)).val).sum := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [accumulate,destination_eq hs,ih,List.map_cons,List.sum_cons]

/-- The counter for the pass starts with the enumerated terms. -/
def readWith (s : List ι) (y : ι → Run K) (x : Col ι k → Run K) : Run K :=
  accumulate s y x (terms s k)

def read (s : List ι) (y₀ : ι → K) (x : Col ι k → K) : Run K :=
  readWith s (fun i => ⟨y₀ i,1⟩) (fun j => ⟨x j,1⟩)

theorem readWith_eq [Fintype ι] (hs : Layout s) (y : ι → Run K) (x : Col ι k → Run K) :
    (readWith s y x).val = Degree.System.read (fun i => (y i).val) (fun j => (x j).val) := by
  rw [readWith,accumulate_eq hs,terms_sum hs]
  rfl

theorem read_eq [Fintype ι] (hs : Layout s) (y₀ : ι → K) (x : Col ι k → K) :
    (read s y₀ x).val = Degree.System.read y₀ x :=
  readWith_eq hs (fun i => ⟨y₀ i,1⟩) (fun j => ⟨x j,1⟩)

end ECSolve.Project
