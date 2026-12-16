import ECSolve.DetPoly
import ECSolve.DetHKZ

/-!
# Polynomial dimension bounds for the lattice interfaces

These statements compute the same output values as the lattice helpers.
The binary programs use elimination and updated-row determinants.
-/

namespace ECSolve.Det

open Integral TraceCRT.BinaryPT DLog.FastMatrix

variable {I : Type} {X : I → Tree} {r : I → ℕ}

theorem hinv_small {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    (hr : P X r) (hs : Small X r) (hM : PF₂ X (fun i x y => M i x y)) :
    PF₂ X (fun i x y => HKZ.inverse (M i) x y) :=
  hinv_of_adj (idet_small hr hs hM) (iadj_small hr hs hM)

theorem hinv_packed {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    (hM : P X M) : P X (fun i => HKZ.inverse (M i)) := by
  obtain ⟨hr,hs⟩ := packed_rank hM
  exact Program.fin_matrix hr hs hr hs (hinv_small hr hs (Program.fin_matrix_entries hM))

theorem fast_inv_small {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
    (hr : P X r) (hs : Small X r) (hM : PF₂ X (fun i x y => M i x y)) :
    PF₂ X (fun i x y => inverse (M i) x y) := by
  simp only [inverse_eq]
  exact qinv_small hr hs hM

theorem fast_inv_packed {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
    (hM : P X M) : P X (fun i => inverse (M i)) := by
  simp only [inverse_eq]
  exact qinv_packed hM

theorem fast_det_small {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
    (hr : P X r) (hs : Small X r) (hM : PF₂ X (fun i x y => M i x y)) :
    P X (fun i => det (M i)) := by
  simp only [det_eq]
  exact qdet_small hr hs hM

theorem fast_det_packed {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
    (hM : P X M) : P X (fun i => det (M i)) := by
  simp only [det_eq]
  exact qdet_packed hM

end ECSolve.Det
