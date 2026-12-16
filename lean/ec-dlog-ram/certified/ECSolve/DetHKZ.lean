import ECSolve.Det
import ECSolve.HKZInverse

/-!
# Entrywise programs for the cached determinant and inverse interfaces

The executable integer change-of-basis helper returns the determinant
times the adjugate also on inputs whose determinant is not a unit.
-/

namespace ECSolve.Det

open TraceCRT.BinaryPT
open DLog.FastMatrix

variable {I : Type} {X : I → Tree} {r : I → ℕ}

theorem hinv_of_adj {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    (hd : P X (fun i => (M i).det)) (ha : PF₂ X (fun i x y => (M i).adjugate x y)) :
    PF₂ X (fun i x y => HKZ.inverse (M i) x y) := by
  intro J Y σ he x y hx hy
  simp only [HKZ.inverse, tabulate_eq, integerDet_eq, integerAdjugate_eq,
    Matrix.smul_apply, smul_eq_mul]
  exact (hd.pull he).imul (ha he hx hy)

theorem hinv {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ} (hr : P X r)
    (hs : Small X (fun i => (r i + 2)^(r i + 1)))
    (hM : PF₂ X (fun i x y => M i x y)) : PF₂ X (fun i x y => HKZ.inverse (M i) x y) :=
  hinv_of_adj (idet hr hs hM) (iadj hr hs hM)

theorem fast_inv {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} (hr : P X r)
    (hs : Small X (fun i => (r i + 2)^(r i + 1)))
    (hM : PF₂ X (fun i x y => M i x y)) : PF₂ X (fun i x y => inverse (M i) x y) := by
  simp only [inverse_eq]
  exact qinv hr hs hM

theorem fast_det {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} (hr : P X r)
    (hs : Small X (fun i => (r i + 2)^(r i + 1)))
    (hM : PF₂ X (fun i x y => M i x y)) : P X (fun i => det (M i)) := by
  simp only [det_eq]
  exact qdet hr hs hM

end ECSolve.Det
