import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-! Symmetric normalization of the Jacobi theta function. -/
noncomputable section
namespace ECSolve.Jacobi
open Complex
open scoped Real

def W (x y t : ℂ) := exp (π*I*(x^2*t+x*y)) * jacobiTheta₂ (x*t+y) t

theorem even (x y t : ℂ) : W (-x) (-y) t = W x y t := by
  unfold W
  rw [show -x*t + -y = -(x*t+y) by ring, jacobiTheta₂_neg_left]
  ring_nf

theorem trans (x y t : ℂ) (k : ℤ) :
    W x y (t+2*k) = W x (y+2*k*x) t := by
  have h : Function.Periodic (jacobiTheta₂ (x*(t+2*k)+y)) 2 :=
    jacobiTheta₂_add_right _
  have he := h.zsmul k t
  rw [zsmul_eq_mul,mul_comm (k:ℂ)] at he
  unfold W
  rw [he]
  ring_nf

theorem invert (x y t : ℂ) (ht : t ≠ 0) :
    W x y (-1/t) = (-I*t)^(1/2:ℂ) * W y (-x) t := by
  have hn : (-I*t)^(1/2:ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff,not_and_or]
    exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) ht)
  unfold W
  rw [jacobiTheta₂_functional_equation (y*t + -x) t,
    show (y*t + -x)/t = x*(-1/t)+y by field_simp; ring]
  have e : (π:ℂ)*I*(x^2*(-1/t)+x*y) =
      π*I*(y^2*t+y*(-x)) + -π*I*(y*t + -x)^2/t := by field_simp; ring
  rw [e,exp_add]
  field_simp

def pair (s x y t : ℂ) := W x y t * W (s*x) (s*y) t

theorem pair_even (s x y t : ℂ) : pair s (-x) (-y) t = pair s x y t := by
  simp only [pair,mul_neg,even]

theorem pair_trans (s x y t : ℂ) (k : ℤ) :
    pair s x y (t+2*k) = pair s x (y+2*k*x) t := by
  simp only [pair,trans]
  ring_nf

theorem pair_invert (s x y t : ℂ) (ht : t ≠ 0) :
    pair s x y (-1/t) = -I*t * pair s y (-x) t := by
  unfold pair
  rw [invert _ _ _ ht,invert _ _ _ ht,mul_neg,mul_mul_mul_comm,
    ← sq,← cpow_mul_nat]
  norm_num

end ECSolve.Jacobi
