import ECSolve.Height
import ECSolve.Frame
import ECIdentity.Division
import ECIdentity.DivisionHeight

/-!
# Weighted degree of the regular odd quotient

A common multiplier for three adjacent entries gives the exact clearing
exponent for the homogeneous division polynomial. Every step takes place
in the coefficient ring even if the common multiplier is a zero divisor.
-/

namespace ECSolve.Degree

open Finset ECSolve.Height ECIdentity ECIdentity.Division

variable {ι κ A K R : Type*} [CommRing K] [CommRing R] {V : Vars ι K R}

theorem prod_poly {α : Type*} {s : Finset α} {f : α → R} {d : α → ℕ}
    (h : ∀ i ∈ s, Poly V (d i) (f i)) :
    Poly V (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact Poly.one
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (h a (mem_insert_self ..)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem int_poly (z : ℤ) : Poly V 0 (z : R) := by
  simpa only [map_intCast] using Poly.const (V := V) (z : K)

/-- Specializing a weighted integral polynomial at variables of the prescribed
degrees. The source polynomial and the target ring may have different sets of
marked points. -/
theorem eval_bound {p : JetHeight.Ground κ} {d n M : ℕ} (h : JetHeight.Bound p d n)
    {E : WeierstrassCurve R} {x y : κ → R}
    (hvars : ∀ i, Poly V (M * JetHeight.degreeWeight i) (JetHeight.assignments E x y i)) :
    Poly V (M*d) (JetHeight.eval E x y p) := by
  rw [JetHeight.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  apply Poly.sum
  intro u hu
  have hdeg := h.deg u hu
  rw [JetHeight.degWeight, Finsupp.weight_apply, Finsupp.sum] at hdeg
  have hp := prod_poly (s := u.support) (f := fun i => JetHeight.assignments E x y i ^ u i)
    (d := fun i => M * JetHeight.degreeWeight i * u i) (fun i _ => (hvars i).pow (u i))
  refine ((int_poly (p.coeff u)).mul hp).mono ?_
  rw [zero_add]
  refine le_trans ?_ (Nat.mul_le_mul_left M hdeg)
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  simp only [smul_eq_mul, mul_assoc, mul_comm (u i)]

/-- A degree budget on each Weierstrass coefficient. -/
structure Curve (V : Vars ι K R) (E : WeierstrassCurve R) (M : ℕ) : Prop where
  a₁ : Poly V M E.a₁
  a₂ : Poly V M E.a₂
  a₃ : Poly V M E.a₃
  a₄ : Poly V M E.a₄
  a₆ : Poly V M E.a₆

variable {E : WeierstrassCurve R} {M L b : ℕ}

theorem Curve.assignments (h : Curve V E M) {x y : κ → R}
    (hx : ∀ i, Poly V M (x i)) (hy : ∀ i, Poly V (M*2) (y i)) (i : JetHeight.Var κ) :
    Poly V (M * JetHeight.degreeWeight i) (JetHeight.assignments E x y i) := by
  cases i <;> simp only [JetHeight.assignments, JetHeight.degreeWeight, JetHeight.yCount,
    add_zero, mul_one]
  · exact h.a₁
  · exact h.a₂
  · exact h.a₃
  · exact h.a₄
  · exact h.a₆
  · exact hx _
  · exact hy _

theorem Curve.coeff (h : Curve V E M) (hb : Odd b) (j : ℕ) :
    Poly V (M*(b^2-1-2*j)) ((E.preΨ' b).coeff j) := by
  have he := eval_bound (DivisionHeight.coeff_bound_sharp Empty b j)
    (h.assignments (x := fun _ => 0) (y := fun _ => 0) (fun _ => .zero) (fun _ => .zero))
  rw [← Polynomial.coeff_map, ← WeierstrassCurve.map_preΨ', JetHeight.eval_curve,
    DivisionHeight.weight, if_neg (Nat.not_even_iff_odd.mpr hb)] at he
  exact he

theorem Curve.form (h : Curve V E M) (hb : Odd b) {X Z : R}
    (hx : Poly V (L*2) X) (hz : Poly V (L*2) Z) :
    Poly V ((L+M)*(b^2-1)) (Division.form E b X Z) := by
  unfold Division.form Telescope.homogeneous
  apply Poly.sum
  intro j hj
  have hd := two_degree_add_one hb
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have hc := (h.coeff hb j).mono (Nat.mul_le_mul_left M (Nat.sub_le _ _))
  refine ((hc.mul (hx.pow j)).mul (hz.pow (formalDegree b-j))).mono ?_
  rw [add_assoc, ← mul_add, Nat.add_sub_of_le hj', mul_assoc,
    show 2*formalDegree b = b^2-1 by omega, add_mul, add_comm]

variable [AddCommGroup A] {W : A → R} {e v : A} {D : R}

/-- Odd quotient evaluated at the horizontal origin, including all zeros
of the central or shifted entries. -/
theorem Curve.regular (h : Curve V E M) (hb : Odd b)
    (hv : Poly V L (D * W v)) (hp : Poly V L (D * W (v+e)))
    (hm : Poly V L (D * W (v-e))) :
    Poly V ((L+M)*(b^2-1)) (D^(b^2-1) * Division.regular E W e 0 b v) := by
  have hd : 2*formalDegree b = b^2-1 := by have := two_degree_add_one hb; omega
  have hx : Poly V (L*2) (D^2 * numerator W e 0 v) := by
    rw [show D^2 * numerator W e 0 v = -(D * W (v+e) * (D * W (v-e))) by
      unfold numerator; ring, mul_two]
    exact (hp.mul hm).neg
  have hz : Poly V (L*2) (D^2 * W v^2) := by rw [← mul_pow]; exact hv.pow 2
  have hf := h.form hb hx hz
  rw [Division.form, Telescope.homogeneous_scale, hd] at hf
  exact hf

theorem frame_curve {F : Frame A R} (ha : Poly V M F.a) (hr : Poly V M F.r)
    (hs : Poly V M F.s) : Curve V F.curve M :=
  ⟨hr, hs, ha, Poly.zero, Poly.zero⟩

theorem frame_regular {F : Frame A R} (ha : Poly V 1 F.a) (hr : Poly V 1 F.r)
    (hs : Poly V 1 F.s) (hb : Odd b)
    (hv : Poly V L (D * F.W v)) (hp : Poly V L (D * F.W (v+F.e)))
    (hm : Poly V L (D * F.W (v-F.e))) :
    Poly V ((L+1)*(b^2-1)) (D^(b^2-1) * Division.regular F.curve F.W F.e 0 b v) :=
  (frame_curve ha hr hs).regular hb hv hp hm

end ECSolve.Degree
