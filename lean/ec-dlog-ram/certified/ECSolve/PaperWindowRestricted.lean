import ECSolve.PaperWindowScheduled
import ECSolve.PaperWindowRational

noncomputable section
namespace ECSolve.ShortBox.Window
open Gaussian.Gram Gaussian.Gram.RatForm BinaryEC.Duplication Damping Windows
variable {l d N : ℕ} {Z : Type} (E : Lattice l ≃ Z) (S : Squares l N) (Q : Quad l)
  (F : Row l d) (w : Fin d → Interval) (u : Z → ℂ) (x : Z → Fin d → ℤ)
  (M t : ℕ)

def raw : Values (scales w M t) :=
  fun c j i b => ∑ k ∈ (Endpoint.branches (schedule d (exponent w M t))
    (8*radius w M t*radius w M t) (first w M t+i)).indices,
    answers c S Q F w (exponent w M t) (radius w M t) (outer w M t)
      (inner w M t) (first w M t) t j i b k

def estimate := collect (outer w M t) (inner w M t) (first w M t) (raw S Q F w M t)

theorem estimate_error (hs : Summable fun j => ‖u j‖) (hr : ∑' j, ‖u j‖ ≤ 2^t)
    (hw : ∀ j, 0 ≤ S.weight j)
    (hu : ∀ v, u (E v) = factor (S.energy (embed v)) (Q.eval (embed v)))
    (hx : ∀ v j, (F j).eval (embed v) = x (E v) j) :
    ‖toC (estimate S Q F w M t) - restricted w x u‖ ≤ 1/(2:ℝ)^M := by
  let P := schedule d (exponent w M t)
  let s : Inputs w M t P := fun c j i b k => toC (answers c S Q F w
    (exponent w M t) (radius w M t) (outer w M t) (inner w M t) (first w M t) t j i b k)
  have hf : branchFit w x M t P u s :=
    fun c => precise c E S Q F w u x _ _ _ _ _ _ hs hr hw hu hx
  have h := assembled_error w x hs hr (gather_fit w x P (scheduled _ _) u s hf)
  rw [estimate,collect_eq]
  simp only [raw,toC_sum]
  exact h

end ECSolve.ShortBox.Window
