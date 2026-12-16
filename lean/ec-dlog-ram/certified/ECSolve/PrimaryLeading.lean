import ECSolve.PrimaryQuadratic
import Mathlib.Algebra.Polynomial.Expand

/-!
# Two coefficients at infinity

For f = A + BV use the polynomial A(T²) + T³B(T²). Substitution into the
curve equation only respects multiplication up to terms of lower degree.
The error has degree at most the product degree minus two, enough for the
leading and next coefficients. Their ratio, with the leading coefficient
in the denominator, is additive on products and vanishes on units.
-/

noncomputable section
namespace ECSolve.Primary

open Polynomial WeierstrassCurve Affine CoordinateRing
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {W : Affine K}

/-- Formal substitution of T² for X and T³ for the shifted ordinate. -/
def topPoly (A B : K[X]) := expand K 2 A + expand K 2 B * X^3

theorem degree_topPoly (A : K[X]) {B : K[X]} (hb : B ≠ 0) :
    (topPoly A B).natDegree = max (A.natDegree*2) (B.natDegree*2+3) := by
  have hB : (expand K 2 B * X^3).natDegree = B.natDegree*2+3 := by
    rw [natDegree_mul ((expand_ne_zero (by decide : 0 < 2)).mpr hb)
      (pow_ne_zero _ X_ne_zero),natDegree_expand,natDegree_X_pow]
  have hA := natDegree_expand 2 A
  unfold topPoly
  rcases lt_or_ge (A.natDegree*2) (B.natDegree*2+3) with h | h
  · rw [natDegree_add_eq_right_of_natDegree_lt (by omega),hB,max_eq_right h.le]
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega),hA,max_eq_left h]

theorem topPoly_eq_zero {A B : K[X]} (h : topPoly A B = 0) : A = 0 ∧ B = 0 := by
  by_cases hb : B = 0
  · rw [hb,topPoly,map_zero,zero_mul,add_zero,expand_eq_zero (by decide : 0 < 2)] at h
    exact ⟨h,hb⟩
  have e := degree_topPoly A hb
  rw [h,natDegree_zero] at e
  omega

def expansion (f : W.CoordinateRing) : K[X] :=
  topPoly (exists_part f).choose (exists_part f).choose_spec.choose

theorem expansion_part (A B : K[X]) : expansion (part W A B) = topPoly A B := by
  obtain ⟨ha,hb⟩ := part_eq (exists_part (part W A B)).choose_spec.choose_spec
  unfold expansion
  exact congrArg₂ topPoly ha hb

theorem expansion_base (A : K[X]) : expansion (base W A) = expand K 2 A := by
  rw [← part_base,expansion_part,topPoly,map_zero,zero_mul,add_zero]

theorem expansion_one : expansion (1 : W.CoordinateRing) = 1 := by
  rw [← map_one (base W),expansion_base,map_one]

theorem expansion_ne_zero {f : W.CoordinateRing} (h : f ≠ 0) : expansion f ≠ 0 := by
  obtain ⟨A,B,rfl⟩ := exists_part f
  rw [expansion_part]
  intro he
  obtain ⟨ha,hb⟩ := topPoly_eq_zero he
  exact h (by rw [ha,hb,part_base,map_zero])

def ratio (f : W.CoordinateRing) : K := (expansion f).nextCoeff / (expansion f).leadingCoeff

theorem ratio_one : ratio (1 : W.CoordinateRing) = 0 := by
  simp [ratio,expansion_one,nextCoeff]

private theorem two_terms {F D : K[X]} (h : D = 0 ∨ D.natDegree+2 ≤ F.natDegree) :
    (F+D).natDegree = F.natDegree ∧ (F+D).leadingCoeff = F.leadingCoeff ∧
      (F+D).nextCoeff = F.nextCoeff := by
  rcases h with rfl | h
  · simp
  have e : (F+D).natDegree = F.natDegree :=
    natDegree_add_eq_left_of_natDegree_lt (by omega)
  refine ⟨e, ?_, ?_⟩
  · rw [leadingCoeff,e,coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree <
      F.natDegree),add_zero]
    rfl
  rw [nextCoeff_of_natDegree_pos (by omega),nextCoeff_of_natDegree_pos (by omega),e,
    coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < F.natDegree-1),add_zero]

variable [NeZero (2 : K)]

set_option maxHeartbeats 600000 in
theorem expansion_mul {f g : W.CoordinateRing} (hf : f ≠ 0) (hg : g ≠ 0) :
    (expansion (f*g)).natDegree = (expansion f * expansion g).natDegree ∧
    (expansion (f*g)).leadingCoeff = (expansion f * expansion g).leadingCoeff ∧
    (expansion (f*g)).nextCoeff = (expansion f * expansion g).nextCoeff := by
  obtain ⟨A,B,rfl⟩ := exists_part f
  obtain ⟨D,E,rfl⟩ := exists_part g
  have hn := natDegree_mul (expansion_ne_zero hf) (expansion_ne_zero hg)
  rw [expansion_part,expansion_part] at hn
  rw [part_mul,expansion_part,expansion_part,expansion_part]
  rw [show topPoly (A*D+cubic W*B*E) (A*E+B*D) =
    topPoly A B * topPoly D E + expand K 2 ((cubic W - X^3) * B * E) by
      simp only [topPoly,map_add,map_mul,map_sub,map_pow,expand_X]
      ring]
  apply two_terms
  by_cases hb : B = 0
  · exact .inl (by simp [hb])
  by_cases he : E = 0
  · exact .inl (by simp [he])
  right
  rw [hn,degree_topPoly _ hb,degree_topPoly _ he,natDegree_expand]
  have hd : ((cubic W - X^3) * B * E).natDegree ≤ 2 + B.natDegree + E.natDegree :=
    natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (cubic_bound W) le_rfl)) le_rfl)
  omega

theorem expansion_degree_mul {f g : W.CoordinateRing} (hf : f ≠ 0) (hg : g ≠ 0) :
    (expansion (f*g)).natDegree = (expansion f).natDegree + (expansion g).natDegree := by
  rw [(expansion_mul hf hg).1,natDegree_mul (expansion_ne_zero hf) (expansion_ne_zero hg)]

theorem ratio_mul {f g : W.CoordinateRing} (hf : f ≠ 0) (hg : g ≠ 0) :
    ratio (f*g) = ratio f + ratio g := by
  obtain ⟨_,hl,hn⟩ := expansion_mul hf hg
  have ha := leadingCoeff_ne_zero.mpr (expansion_ne_zero hf)
  have hb := leadingCoeff_ne_zero.mpr (expansion_ne_zero hg)
  unfold ratio
  rw [hl,hn,leadingCoeff_mul,← coeff_one_reverse,reverse_mul (mul_ne_zero ha hb),
    mul_coeff_one,coeff_zero_reverse,coeff_zero_reverse,coeff_one_reverse,coeff_one_reverse]
  field_simp
  ring

theorem ratio_pow {f : W.CoordinateRing} (hf : f ≠ 0) (n : ℕ) :
    ratio (f^n) = n • ratio f := by
  induction n with
  | zero => rw [pow_zero,ratio_one,zero_smul]
  | succ n ih => rw [pow_succ,ratio_mul (pow_ne_zero _ hf) hf,ih,succ_nsmul]

theorem ratio_unit (u : W.CoordinateRingˣ) : ratio u.val = 0 := by
  have h := expansion_degree_mul u.ne_zero u⁻¹.ne_zero
  rw [Units.mul_inv,expansion_one,natDegree_one] at h
  rw [ratio,nextCoeff,if_pos (by omega),zero_div]

theorem ratio_span {f g : W.CoordinateRing} (hf : f ≠ 0) (h : Ideal.span {f} = Ideal.span {g}) :
    ratio f = ratio g := by
  obtain ⟨u,rfl⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  rw [ratio_mul hf u.ne_zero,ratio_unit,add_zero]

theorem degree_conjugate (f : W.CoordinateRing) :
    (expansion (conjugate W f)).natDegree = (expansion f).natDegree := by
  obtain ⟨A,B,rfl⟩ := exists_part f
  rw [conjugate_part,expansion_part,expansion_part]
  by_cases hb : B = 0
  · rw [hb,neg_zero]
  rw [degree_topPoly _ (neg_ne_zero.mpr hb),degree_topPoly _ hb,natDegree_neg]

theorem expansion_degree_norm {A B : K[X]} (h : part W A B ≠ 0) :
    (expansion (part W A B)).natDegree = (A^2 - cubic W*B^2).natDegree := by
  have h' : conjugate W (part W A B) ≠ 0 := by
    rw [conjugate_part]
    intro e
    obtain ⟨ha,hb⟩ := part_eq_zero e
    exact h (by rw [ha,neg_eq_zero.mp hb,part_base,map_zero])
  have e := expansion_degree_mul h h'
  rw [degree_conjugate,part_norm,expansion_base,natDegree_expand] at e
  omega

end ECSolve.Primary
