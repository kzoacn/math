import ECSolve.PaperThetaGroup
import ECSolve.PaperThetaLattice

noncomputable section
namespace ECSolve.Jacobi
open Complex
open scoped Real

theorem W_sum (x t : ℂ) (ht : 0 < t.im) :
    HasSum (fun n : ℤ => exp (π*I*((n:ℂ)+x)^2*t)) (W x 0 t) := by
  unfold W
  refine ((hasSum_jacobiTheta₂_term (x*t+0) ht).mul_left _).congr_fun ?_
  intro n
  unfold jacobiTheta₂_term
  rw [← exp_add]
  congr 1
  ring

theorem W_shift (x t : ℂ) (ht : 0 < t.im) (p q : ℤ) :
    W (x+p) q t = exp (π*I*((x+p)*q)) * W x 0 t := by
  have hx : W (x+p) 0 t = W x 0 t := by
    apply (W_sum (x+p) t ht).unique
    refine ((Equiv.addRight p).hasSum_iff.mpr (W_sum x t ht)).congr_fun ?_
    intro n
    simp [add_assoc,add_comm]
  rw [← hx]
  have h : Function.Periodic (fun z => jacobiTheta₂ z t) 1 :=
    fun z => jacobiTheta₂_add_left z t
  have he := h.zsmul q ((x+p)*t)
  simp only [zsmul_eq_mul,mul_one] at he
  unfold W
  rw [he,add_zero,mul_zero,add_zero,← mul_assoc,← exp_add]
  ring_nf

theorem pair_shift (A : ℕ) (x t : ℂ) (ht : 0 < t.im) (p q r : ℤ)
    (hx : ((A:ℂ)^2+1)*x = r) :
    pair (-(A:ℂ)) (x+p) (2*q) t = pair (-(A:ℂ)) x 0 t := by
  unfold pair
  rw [mul_zero,show (2:ℂ)*q = ((2*q:ℤ):ℂ) by push_cast; rfl,
    show -(A:ℂ)*(x+p) = -A*x + ((-(A:ℤ)*p:ℤ):ℂ) by push_cast; ring,
    show -(A:ℂ)*((2*q:ℤ):ℂ) = ((-(A:ℤ)*(2*q):ℤ):ℂ) by push_cast; ring,
    W_shift _ _ ht,W_shift _ _ ht,mul_mul_mul_comm,← exp_add]
  have he := exp_int_mul_two_pi_mul_I ((r+((A:ℤ)^2+1)*p)*q)
  push_cast at he ⊢
  rw [← hx] at he
  convert congrArg (fun a : ℂ => a * (W x 0 t * W (-A*x) 0 t)) he using 1
  · ring_nf
  · simp

theorem regular {t : ℂ} (ht : 0 < t.im) : Regular t := by
  intro c d h he
  have hi := congrArg Complex.im he
  simp [mul_im] at hi
  have hc : c = 0 := by
    by_contra hn
    simp [hn,ht.ne'] at hi
  simp [hc] at he
  simp [hc,he] at h

end ECSolve.Jacobi

namespace ECSolve.ShortBox.Theta
open Jacobi Complex UpperHalfPlane
open scoped Real
variable {A : ℕ} (z : Label A 1)

def scale (A : ℕ) : ℂ := (A:ℂ)^2+1
def offset := ((z 0).val:ℂ) / scale A

theorem scale_ne (A : ℕ) : scale A ≠ 0 := by
  unfold scale
  exact_mod_cast (show A^2+1 ≠ 0 by omega)

theorem im_scaled (A : ℕ) (τ : ℍ) : 0 < (2*scale A*(τ:ℂ)).im := by
  rw [show scale A = ((A:ℝ)^2+1:ℝ) by unfold scale; push_cast; rfl]
  simp [Complex.mul_im,sq]
  have := τ.im_pos
  positivity

theorem theta_pair (τ : ℍ) :
    theta z τ = pair (-(A:ℂ)) (offset z) 0 (2*scale A*τ) := by
  unfold pair
  rw [mul_zero]
  symm
  apply (W_sum _ _ (im_scaled A τ)).mul_eq (W_sum _ _ (im_scaled A τ))
  refine (rotated_sum z τ).congr_fun ?_
  intro p
  rw [Function.Periodic.qParam,← exp_natCast_mul,← exp_add]
  congr 1
  have hn : 0 ≤ normSq (point z p) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [← Int.cast_natCast (normSq (point z p)).toNat,Int.toNat_of_nonneg hn,id_norm]
  unfold offset
  push_cast
  have hs := scale_ne A
  unfold scale at *
  field_simp
  ring

end ECSolve.ShortBox.Theta
