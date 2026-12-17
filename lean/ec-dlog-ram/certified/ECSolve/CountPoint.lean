import ECSolve.CountKummer
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Cofinite identities on the Weierstrass curve

A degree argument uses a cofinite identity on geometric points. It suffices
to take the complement of a finite set in the ordinary set of points. No
scheme structure is needed for the arguments here.
-/

noncomputable section

namespace ECSolve.Count

open WeierstrassCurve WeierstrassCurve.Affine Polynomial Filter

variable {K : Type*} [Field K] {W : Affine K}

lemma px_eq {P Q : W.Point} (hp : P ≠ 0) (hq : Q ≠ 0) (he : px P = px Q) :
    P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some _ _ _ =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some _ _ _ => exact Point.X_eq_iff.mp he

lemma tendsto_px : Tendsto (px (W := W)) cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro x
  rw [Set.finite_coe_iff]
  by_cases hx : ∃ P : W.Point, P ≠ 0 ∧ px P = x
  · obtain ⟨P,hp,rfl⟩ := hx
    apply ((Set.finite_singleton (-P)).insert P |>.insert 0).subset
    intro Q hq
    by_cases h : Q = 0
    · exact Or.inl h
    exact Or.inr (px_eq h hp hq)
  refine (Set.finite_singleton 0).subset ?_
  intro Q hq
  by_contra hn
  exact hx ⟨Q,hn,hq⟩

lemma cofinite_eval {p : K[X]} (hp : p ≠ 0) : ∀ᶠ x in cofinite, p.eval x ≠ 0 := by
  apply eventually_cofinite.mpr
  simp only [ne_eq,not_not]
  exact Set.not_infinite.mp fun h => hp (p.eq_zero_of_infinite_isRoot h)

lemma cofinite_eval_px {p : K[X]} (hp : p ≠ 0) :
    ∀ᶠ P : W.Point in cofinite, p.eval (px P) ≠ 0 :=
  tendsto_px.eventually (cofinite_eval hp)

lemma cofinite_zero_hom {G : Type*} [AddCommGroup G] [Infinite G] {f : G →+ G}
    (h : ∀ᶠ x in cofinite, f x = 0) : f = 0 := by
  ext x
  have hi : Function.Injective (fun y => x+y) := fun _ _ he => add_left_cancel he
  obtain ⟨y,hy,hxy⟩ := (h.and (hi.tendsto_cofinite.eventually h)).exists
  rw [map_add,hy,add_zero] at hxy
  exact hxy

lemma coprime_eval_ne {p q : K[X]} (h : IsCoprime p q) (x : K) :
    ¬ (p.eval x = 0 ∧ q.eval x = 0) := by
  rintro ⟨hp,hq⟩
  obtain ⟨a,b,hab⟩ := h
  have e := congrArg (Polynomial.eval x) hab
  simp [hp,hq] at e

variable [IsAlgClosed K]

lemma coprime_of_eval_ne {p q : K[X]} (h : ∀ x, ¬ (p.eval x = 0 ∧ q.eval x = 0)) :
    IsCoprime p q := by
  classical
  rw [← EuclideanDomain.gcd_isUnit_iff,Polynomial.isUnit_iff_degree_eq_zero]
  by_contra hd
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hd
  exact h x ⟨hx.dvd (EuclideanDomain.gcd_dvd_left _ _), hx.dvd (EuclideanDomain.gcd_dvd_right _ _)⟩

lemma ordinate (hΔ : W.Δ ≠ 0) (x : K) : ∃ y, W.Nonsingular x y := by
  let f : K[X] := C 1 * X^2 + C (lin W x)*X + C (-rhs W x)
  have hf : f.degree = 2 := degree_quadratic one_ne_zero
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root f (by rw [hf]; exact two_ne_zero)
  apply Exists.intro y
  rw [← equation_iff_nonsingular_of_Δ_ne_zero hΔ,equation_iff]
  simp only [IsRoot,f,eval_add,eval_mul,eval_pow,eval_X,eval_C,lin,rhs] at hy
  linear_combination hy

lemma infinite_points (hΔ : W.Δ ≠ 0) : Infinite W.Point := by
  apply Infinite.of_surjective (px (W := W))
  intro x
  obtain ⟨y,hy⟩ := ordinate hΔ x
  exact ⟨.some x y hy,rfl⟩

lemma cofinite_zero_poly (hΔ : W.Δ ≠ 0) {p : K[X]}
    (h : ∀ᶠ P : W.Point in cofinite, p.eval (px P) = 0) : p = 0 := by
  letI := infinite_points hΔ
  by_contra hp
  obtain ⟨_,he,hne⟩ := (h.and (cofinite_eval_px hp)).exists
  exact hne he

lemma cofinite_eq_poly (hΔ : W.Δ ≠ 0) {p q : K[X]}
    (h : ∀ᶠ P : W.Point in cofinite, p.eval (px P) = q.eval (px P)) : p = q := by
  apply sub_eq_zero.mp
  apply cofinite_zero_poly hΔ
  exact h.mono fun P he => by rw [eval_sub,he,sub_self]

lemma exists_point (hΔ : W.Δ ≠ 0) {x z : K} (hne : ¬ (x = 0 ∧ z = 0)) :
    ∃ P : W.Point, Represents x z P := by
  by_cases hz : z = 0
  · exact ⟨0,represents_zero.mpr ⟨fun h => hne ⟨h,hz⟩,hz⟩⟩
  obtain ⟨y,h⟩ := ordinate hΔ (x/z)
  exact ⟨.some _ y h,(represents_some _).mpr ⟨hz,(mul_div_cancel₀ x hz).symm⟩⟩

lemma k_nonzero (hΔ : W.Δ ≠ 0) {x z u w : K} (h : ¬ (x = 0 ∧ z = 0))
    (g : ¬ (u = 0 ∧ w = 0)) :
    ¬ (k₁₁ W x z u w = 0 ∧ k₁₂ W x z u w = 0 ∧ k₂₂ x z u w = 0) := by
  classical
  obtain ⟨P,hp⟩ := exists_point hΔ h
  obtain ⟨Q,hq⟩ := exists_point hΔ g
  exact (both_kummer hp hq).nonzero

end ECSolve.Count
