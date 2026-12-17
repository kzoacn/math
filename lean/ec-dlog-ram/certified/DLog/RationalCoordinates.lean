/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/RationalCoordinates.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.ExactBall
import DLog.SplitGeometry

/-! # Recovering integer coordinates from the traversal -/

namespace DLog.RationalSum

open DLog.Triangular DLog.SplitGeometry
open DLog.ExactBall (coordinates)
open DLog.Enumeration (Coeff)

variable {k l : ℕ}

theorem coordinates_cast {s t : List ℝ} (h : s = t) (p : Coeff s) :
    coordinates s p = coordinates t (castCoeff h p) := by
  subst t
  rfl

private theorem lengths_cons (R : Mat (k + 1)) (s : List ℝ) :
    (lengths R).reverse ++ s =
      R (Fin.last k) (Fin.last k) :: ((lengths (cut R)).reverse ++ s) := by
  rw [lengths, List.ofFn_succ', List.concat_eq_append, List.reverse_concat, List.cons_append]
  rfl

private theorem step (R : Mat (k + 1)) (s : List ℝ) (p : Coeff ((lengths R).reverse ++ s)) :
    triangularEquiv R s p =
      let q := castCoeff (lengths_cons R s) p
      let z := triangularEquiv (cut R) s q.2
      ((Fin.snocEquiv (fun _ : Fin (k + 1) => ℤ)) (q.1, z.1), z.2) := by
  rw [triangularEquiv]
  rfl

/-- One triangular block contributes the reversal of its integer vector,
followed by the coordinates of the untouched tail. -/
theorem triangular_coordinates (R : Mat k) (s : List ℝ) (p : Coeff ((lengths R).reverse ++ s)) :
    coordinates _ p = (List.ofFn (triangularEquiv R s p).1).reverse ++
      coordinates s (triangularEquiv R s p).2 := by
  induction k with
  | zero =>
    have he : (lengths R).reverse ++ s = s := by simp [lengths]
    rw [coordinates_cast he p, triangularEquiv, List.ofFn_zero, List.reverse_nil, List.nil_append]
    rfl
  | succ k ih =>
    rw [coordinates_cast (lengths_cons R s) p, step]
    generalize castCoeff (lengths_cons R s) p = q
    obtain ⟨i, q⟩ := q
    dsimp only [coordinates]
    rw [ih (cut R) q, List.ofFn_succ']
    simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append,
      List.reverse_concat, List.cons_append]

theorem block_coordinates (B : Mat l) (p : Coeff (lengths B).reverse) :
    coordinates _ p = (List.ofFn (blockEquiv B p)).reverse := by
  rw [coordinates_cast (List.append_nil (lengths B).reverse).symm p, triangular_coordinates,
    coordinates, List.append_nil]
  rfl

end DLog.RationalSum
