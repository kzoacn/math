import ECSolve.PrimaryLeading
import ECSolve.PrimaryGenerator

/-!
# Chords and ideal equalities with a leading coefficient ratio

A step records a quotient f/g of regular functions using two integral
principal ideals. No evaluation on an auxiliary curve point is needed.
-/

namespace ECSolve.Primary

open Polynomial WeierstrassCurve Affine CoordinateRing
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {W : Affine K}

/-- A vertical line contributes zero. The nonvertical slope must use
the shifted ordinate even for a general Weierstrass equation. -/
def chord [DecidableEq K] : W.Point → W.Point → K
  | .some x₁ y₁ _, .some x₂ y₂ _ =>
    if x₁ = x₂ ∧ y₁ = W.negY x₂ y₂ then 0 else -(W.slope x₁ x₂ y₁ y₂ + W.a₁ / 2)
  | _, _ => 0

noncomputable section

theorem ratio_vertical (W : Affine K) (x : K) : ratio (XClass W x) = 0 := by
  change ratio (base W (X-C x)) = 0
  rw [ratio,expansion_base,nextCoeff,natDegree_expand,natDegree_X_sub_C,if_neg (by decide),
    coeff_expand (by decide : 0 < 2),if_neg (by decide),zero_div]

theorem ratio_affine {A : K[X]} (ha : A.natDegree ≤ 1) : ratio (part W A 1) = A.coeff 1 := by
  have hd : (topPoly A 1).natDegree = 3 := by
    rw [degree_topPoly A one_ne_zero,natDegree_one]
    omega
  rw [ratio,expansion_part,nextCoeff_of_natDegree_pos (by omega),leadingCoeff,hd,topPoly,
    map_one,one_mul,coeff_add,coeff_add,coeff_expand (by decide : 0 < 2),
    coeff_expand (by decide : 0 < 2),coeff_X_pow,coeff_X_pow]
  norm_num

theorem ratio_line (W : Affine K) (x y s : K) :
    ratio (YClass W (linePolynomial x y s)) = -(s + W.a₁/2) := by
  have he : YClass W (linePolynomial x y s) =
      part W (-(linePolynomial x y s + shift W)) 1 := by
    simp only [YClass,part,ordinate,map_sub,mk_const,map_neg,map_add,map_one]
    ring
  have hl : (linePolynomial x y s).natDegree ≤ 1 := by
    unfold linePolynomial
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact natDegree_mul_le.trans (by simp)
  rw [he,ratio_affine (by
    rw [natDegree_neg]
    exact (natDegree_add_le _ _).trans (max_le hl (shift_bound W)))]
  simp [linePolynomial,shift,coeff_C_mul]

/-- The principal quotient f/g relates two integral ideals, and its
normalized next coefficient is c. -/
def Rel (I J : Ideal W.CoordinateRing) (c : K) : Prop :=
  ∃ f g : W.CoordinateRing, f ≠ 0 ∧ g ≠ 0 ∧
    Ideal.span {g} * I = Ideal.span {f} * J ∧ c = ratio f - ratio g

namespace Rel

variable {I J L M : Ideal W.CoordinateRing} {c d : K}

theorem refl (I : Ideal W.CoordinateRing) : Rel I I 0 :=
  ⟨1,1,one_ne_zero,one_ne_zero,rfl,(sub_self _).symm⟩

variable [NeZero (2 : K)]

theorem mul (h : Rel I J c) (h' : Rel L M d) : Rel (I*L) (J*M) (c+d) := by
  obtain ⟨f,g,hf,hg,e,rfl⟩ := h
  obtain ⟨f',g',hf',hg',e',rfl⟩ := h'
  refine ⟨f*f',g*g',mul_ne_zero hf hf',mul_ne_zero hg hg',?_,?_⟩
  · rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,
      mul_mul_mul_comm,e,e',mul_mul_mul_comm]
  rw [ratio_mul hf hf',ratio_mul hg hg']
  ring

theorem trans (h : Rel I J c) (h' : Rel J M d) : Rel I M (c+d) := by
  obtain ⟨f,g,hf,hg,e,rfl⟩ := h
  obtain ⟨f',g',hf',hg',e',rfl⟩ := h'
  refine ⟨f*f',g*g',mul_ne_zero hf hf',mul_ne_zero hg hg',?_,?_⟩
  · rw [← Ideal.span_singleton_mul_span_singleton,← Ideal.span_singleton_mul_span_singleton,
      mul_comm (Ideal.span {g}),mul_assoc,e,mul_left_comm,e',mul_assoc]
  rw [ratio_mul hf hf',ratio_mul hg hg']
  ring

theorem pow_char (h : Rel I J c) (p : ℕ) [CharP K p] : Rel (I^p) (J^p) 0 := by
  obtain ⟨f,g,hf,hg,e,_⟩ := h
  refine ⟨f^p,g^p,pow_ne_zero _ hf,pow_ne_zero _ hg,?_,?_⟩
  · rw [← Ideal.span_singleton_pow,← Ideal.span_singleton_pow,← mul_pow,← mul_pow,e]
  rw [ratio_pow hf,ratio_pow hg,nsmul_eq_mul,nsmul_eq_mul,CharP.cast_eq_zero K p,
    zero_mul,zero_mul,sub_zero]

theorem principal {a b : W.CoordinateRing} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Rel (Ideal.span {a}) (Ideal.span {b}) c) : c = ratio a - ratio b := by
  obtain ⟨f,g,hf,hg,e,rfl⟩ := h
  rw [Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton] at e
  have hh := ratio_span (mul_ne_zero hg ha) e
  rw [ratio_mul hg ha,ratio_mul hf hb] at hh
  linear_combination -hh

theorem generator {a : W.CoordinateRing} (ha : a ≠ 0) (h : Rel (Ideal.span {a}) 1 c) :
    c = ratio a := by
  have hh : Rel (Ideal.span {a}) (Ideal.span {(1 : W.CoordinateRing)}) c := by simpa using h
  simpa only [ratio_one,sub_zero] using principal ha one_ne_zero hh

end Rel

theorem chord_relation [DecidableEq K] (P Q : W.Point) :
    Rel (pointIdeal P * pointIdeal Q) (pointIdeal (P+Q)) (chord P Q) := by
  cases P with
  | zero =>
    rw [← Point.zero_def,pointIdeal_zero,one_mul,zero_add]
    cases Q <;> exact Rel.refl _
  | some a b h =>
    cases Q with
    | zero =>
      rw [← Point.zero_def,pointIdeal_zero,mul_one,add_zero]
      exact Rel.refl _
    | some x y h' =>
      by_cases hv : a = x ∧ b = W.negY x y
      · refine ⟨XClass W x,1,XClass_ne_zero x,one_ne_zero,?_,?_⟩
        · rw [Point.add_of_Y_eq hv.1 hv.2,pointIdeal_zero,mul_one,pointIdeal_some,
            pointIdeal_some,hv.1,hv.2,XYIdeal_neg_mul h',Ideal.span_singleton_one,Ideal.top_mul]
          rfl
        rw [chord,if_pos hv,ratio_vertical,ratio_one,sub_zero]
      let s := W.slope a x b y
      refine ⟨YClass W (linePolynomial a b s),XClass W (W.addX a x s),
        YClass_ne_zero _,XClass_ne_zero _,?_,?_⟩
      · rw [Point.add_some hv,pointIdeal_some,pointIdeal_some,pointIdeal_some]
        exact XYIdeal_mul_XYIdeal h.1 h'.1 hv
      rw [chord,if_neg hv,ratio_line,ratio_vertical,sub_zero]

end
end ECSolve.Primary
