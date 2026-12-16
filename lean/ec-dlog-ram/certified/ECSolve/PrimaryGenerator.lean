import ECSolve.PrimaryQuadratic

/-!
# Generators of powers of point ideals

For an n-torsion affine point R = (x,y) the nth power of its ideal has a
generator f. Its norm is a nonzero constant times (X-x)^n. If R differs
from its negative, then the two coordinates of f are coprime. The latter
assertion follows by evaluating a suitable ideal membership at -R.
-/

noncomputable section
namespace ECSolve.Primary

open Polynomial WeierstrassCurve Affine CoordinateRing
open scoped Polynomial.Bivariate nonZeroDivisors

variable {K : Type*} [Field K] {W : Affine K} {n : ℕ} {x y : K}

def pointIdeal : W.Point → Ideal W.CoordinateRing
  | .zero => 1
  | .some x y _ => XYIdeal W x (C y)

@[simp] theorem pointIdeal_zero : pointIdeal (0 : W.Point) = 1 := rfl

@[simp] theorem pointIdeal_some (h : W.Nonsingular x y) :
    pointIdeal (Point.some x y h) = XYIdeal W x (C y) := rfl

theorem power_generator [DecidableEq K] {P : W.Point} (hP : n • P = 0) :
    ∃ f : W.CoordinateRing, f ≠ 0 ∧ pointIdeal P ^ n = Ideal.span {f} := by
  cases P with
  | zero => exact ⟨1,one_ne_zero,by simp [pointIdeal]⟩
  | some a b h =>
    have he : (↑(XYIdeal' h ^ n) : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
        ↑(XYIdeal W a (C b) ^ n) := by
      rw [Units.val_pow_eq_pow_val,FractionalIdeal.coeIdeal_pow,XYIdeal'_eq]
    rw [pointIdeal_some,← ClassGroup.mk_eq_one_of_coe_ideal he,map_pow]
    have hc := congrArg (fun T : W.Point => (Point.toClass T).toMul) hP
    simp only [map_nsmul,toMul_nsmul,map_zero,toMul_zero] at hc
    exact hc

theorem odd_y_ne [DecidableEq K] (h : W.Nonsingular x y) (hn : Odd n)
    (hP : n • Point.some _ _ h = 0) : y ≠ W.negY x y := by
  intro hy
  obtain ⟨k,hk⟩ := hn
  have hd : (2:ℕ) • Point.some _ _ h = 0 := by
    rw [two_nsmul,Point.add_self_of_Y_eq hy]
  rw [hk,add_nsmul,Nat.mul_comm,mul_smul,hd,smul_zero,zero_add,one_nsmul] at hP
  exact Point.some_ne_zero h hP

def specialize (h : W.Equation x y) : W.CoordinateRing →+* K :=
  AdjoinRoot.lift (evalRingHom x) y <| by
    simp only [polynomial,eval₂_sub,eval₂_add,eval₂_mul,eval₂_C,eval₂_X_pow,eval₂_X,
      coe_evalRingHom,eval_mul,eval_add,eval_C,eval_X,eval_pow]
    linear_combination (equation_iff ..).mp h

theorem specialize_base (h : W.Equation x y) (A : K[X]) :
    specialize h (base W A) = A.eval x := AdjoinRoot.lift_of _

theorem specialize_root (h : W.Equation x y) : specialize h (mk W Y) = y := by
  change specialize h (AdjoinRoot.root W.polynomial) = _
  rw [specialize,AdjoinRoot.lift_root]

theorem not_both_zero (h : W.Nonsingular x y) (hy : y ≠ W.negY x y) {A B : K[X]}
    (hgen : XYIdeal W x (C y) ^ n = Ideal.span {part W A B}) :
    ¬(A.eval x = 0 ∧ B.eval x = 0) := by
  rintro ⟨ha,hb⟩
  have nh := (equation_neg ..).mpr h.1
  have hs : specialize nh (part W A B) = 0 := by
    rw [part,map_add,map_mul,specialize_base,specialize_base,ha,hb,zero_mul,add_zero]
  have ht : specialize nh (YClass W (C y)) ≠ 0 := by
    rw [YClass,map_sub,map_sub,specialize_root,mk_const,specialize_base,eval_C]
    exact sub_ne_zero.mpr hy.symm
  have hm : YClass W (C y) ^ n ∈ XYIdeal W x (C y) ^ n :=
    Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n
  rw [hgen,Ideal.mem_span_singleton] at hm
  have hd := map_dvd (specialize nh) hm
  rw [hs,map_pow,zero_dvd_iff] at hd
  exact pow_ne_zero n ht hd

variable [NeZero (2 : K)]

theorem norm_generator (h : W.Nonsingular x y) {A B : K[X]}
    (hgen : XYIdeal W x (C y) ^ n = Ideal.span {part W A B}) :
    ∃ c : K, c ≠ 0 ∧ A^2 - cubic W * B^2 = C c * (X-C x)^n := by
  have hj := congrArg (Ideal.map (conjugate W)) hgen
  rw [Ideal.map_pow,conjugate_ideal,Ideal.map_span,Set.image_singleton] at hj
  have he : Ideal.span {base W ((X-C x)^n)} =
      Ideal.span {base W (A^2 - cubic W * B^2)} := by
    rw [map_pow,← Ideal.span_singleton_pow,← part_norm]
    change XIdeal W x ^ n = _
    rw [← XYIdeal_neg_mul h,mul_pow,hj,hgen,mul_comm,
      Ideal.span_singleton_mul_span_singleton]
  have hh := Ideal.span_singleton_eq_span_singleton.mp he
  obtain ⟨u,hu⟩ := associated_of_dvd_dvd (base_dvd hh.dvd) (base_dvd hh.symm.dvd)
  obtain ⟨c,hc,he⟩ := Polynomial.isUnit_iff.mp u.isUnit
  exact ⟨c,hc.ne_zero,by rw [he,mul_comm (↑u : K[X]),hu]⟩

theorem coprime_generator (h : W.Nonsingular x y) (hy : y ≠ W.negY x y) (hn : 0 < n)
    {A B : K[X]} (hgen : XYIdeal W x (C y) ^ n = Ideal.span {part W A B}) :
    IsCoprime A B := by
  obtain ⟨c,hc,hN⟩ := norm_generator h hgen
  have hp : IsCoprime (X-C x) B := by
    rw [(irreducible_X_sub_C x).coprime_iff_not_dvd,dvd_iff_isRoot]
    intro he
    change B.eval x = 0 at he
    have hv := congrArg (eval x) hN
    simp only [eval_pow,eval_sub,eval_mul,eval_X,eval_C,he,sub_self,
      zero_pow hn.ne',zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hv
    exact not_both_zero h hy hgen ⟨sq_eq_zero_iff.mp hv,he⟩
  have hunit : IsCoprime (C c) B := by
    exact ⟨C c⁻¹,0,by rw [← map_mul,inv_mul_cancel₀ hc,map_one,zero_mul,add_zero]⟩
  have h' : IsCoprime (A^2 + (-(cubic W * B))*B) B := by
    rw [show A^2 + (-(cubic W * B))*B = A^2 - cubic W*B^2 by ring,hN]
    exact hunit.mul_left hp.pow_left
  have h'' := h'.of_add_mul_right_left
  rw [pow_two] at h''
  exact h''.of_mul_left_left

end ECSolve.Primary
