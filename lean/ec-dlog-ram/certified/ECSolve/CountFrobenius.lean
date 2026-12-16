import ECSolve.CountDegree

/-!
# The first Frobenius degree

To obtain a rational function for the abscissa of P + F(P), reduce
Y^q to a linear polynomial in Y. Negation then removes the last
coefficient of Y, including over fields of characteristic two.
-/

noncomputable section
namespace ECSolve.Count

open WeierstrassCurve WeierstrassCurve.Affine Polynomial Filter

variable {K : Type*} [Field K] {W : Affine K} {q : ℕ}

/-- The two entries encode the constant and linear terms modulo the curve
equation, with no division by the second entry. -/
def reduceY (W : Affine K) : ℕ → Coord K
  | 0 => ⟨1,0⟩
  | n+1 =>
    let h := reduceY W n
    ⟨h.den * rhs (W.map C) X, h.num - h.den * lin (W.map C) X⟩

lemma reduceY_spec {x y : K} (h : W.Equation x y) (n : ℕ) :
    (reduceY W n).num.eval x + (reduceY W n).den.eval x * y = y^n := by
  induction n with
  | zero => simp [reduceY]
  | succ n ih =>
    have he := equation_short h
    have h₁ : (rhs (W.map C) X).eval x = rhs W x := by simp [rhs]
    have h₂ : (lin (W.map C) X).eval x = lin W x := by simp [lin]
    rw [reduceY,pow_succ,← ih]
    simp only [eval_mul,eval_sub,h₁,h₂]
    linear_combination -(reduceY W n).den.eval x * he

lemma remove_y {x y u v a b : K} (h : W.Equation x y) (hv : a+b*y = v)
    (hn : a + b * W.negY x y = W.negY u v) :
    chord W x u - lin W x * a - 2*b*rhs W x = sec W x y u v := by
  have hh := equation_short h
  have h₁ : W.negY x y = -y - lin W x := by rw [negY,lin]; ring
  have h₂ : W.negY u v = -v - lin W u := by rw [negY,lin]; ring
  rw [h₁,h₂] at hn
  unfold sec
  linear_combination 2*b*hh + y*hn - (y+lin W x)*hv

def powered (q : ℕ) : Coord K := ⟨X^q,1⟩

lemma powered_good (hq : 0 < q) : (powered (K := K) q).Good := by
  refine ⟨degree_lt_degree ?_,⟨0,1,?_⟩⟩
  · simpa [powered] using hq
  · simp [powered]

lemma powered_ne_X (K : Type*) [Field K] (hq : 1 < q) : (X : K[X]) - X^q ≠ 0 := by
  intro he
  have h := congrArg natDegree (sub_eq_zero.mp he)
  rw [natDegree_X,natDegree_X_pow] at h
  omega

/-- Unreduced abscissa of P + F(P). -/
def sumRaw (W : Affine K) (q : ℕ) : Coord K :=
  let R := W.map (C : K →+* K[X])
  let Y := reduceY W q
  ⟨chord R X (X^q) - lin R X * Y.num - 2*Y.den*rhs R X,(X-X^q)^2⟩

variable [DecidableEq K]

def Frobenius (F : W.Point →+ W.Point) (q : ℕ) : Prop :=
  ∀ {x y : K} (h : W.Nonsingular x y),
    ∃ h' : W.Nonsingular (x^q) (y^q), F (.some _ _ h) = .some _ _ h'

namespace Frobenius

variable {F : W.Point →+ W.Point}

lemma model (hf : Frobenius F q) : (powered q).Models F := by
  apply Coord.models_of_affine
  intro x y h
  obtain ⟨h',he⟩ := hf h
  rw [he]
  simp [Coord.At,powered]

lemma degree (hf : Frobenius F q) (hq : 0 < q) : HasDegree F q :=
  ⟨powered q,powered_good hq,hf.model,by simp [powered]⟩

lemma negY_power (hf : Frobenius F q) {x y : K} (h : W.Nonsingular x y) :
    (W.negY x y)^q = W.negY (x^q) (y^q) := by
  have hn := (nonsingular_neg ..).mpr h
  obtain ⟨_,he⟩ := hf h
  obtain ⟨_,hu⟩ := hf hn
  rw [← Point.neg_some h,map_neg,he,Point.neg_some] at hu
  exact (Point.some.inj hu).2.symm

lemma raw_at (hf : Frobenius F q) {x y : K} (h : W.Nonsingular x y) (hx : x ≠ x^q) :
    (sumRaw W q).At x ((F+AddMonoidHom.id W.Point) (.some x y h)) := by
  obtain ⟨g,he⟩ := hf h
  rw [AddMonoidHom.add_apply,AddMonoidHom.id_apply,he,add_comm,Point.add_of_X_ne hx]
  have hn := reduceY_spec ((equation_neg ..).mpr h.1) q
  rw [hf.negY_power h] at hn
  have hv := remove_y h.1 (reduceY_spec h.1 q) hn
  rw [sec_eq h.1 g.1 hx] at hv
  apply (represents_some _).mpr
  constructor
  · simp only [sumRaw,eval_pow,eval_sub,eval_X]
    exact pow_ne_zero _ (sub_ne_zero.mpr hx)
  · simpa [sumRaw,chord,lin,rhs] using hv

lemma raw_model (hf : Frobenius F q) (hq : 1 < q) :
    (sumRaw W q).Models (F+AddMonoidHom.id W.Point) := by
  apply ((eventually_cofinite_ne (0 : W.Point)).and (cofinite_eval_px (powered_ne_X K hq))).mono
  rintro (_ | ⟨x,y,h⟩) ⟨hp,hx⟩
  · exact (hp rfl).elim
  apply hf.raw_at h
  simpa [sub_ne_zero] using hx

variable [IsAlgClosed K]

lemma ne_id (hf : Frobenius F q) (hΔ : W.Δ ≠ 0) (hq : 1 < q) :
    F ≠ AddMonoidHom.id W.Point := by
  intro he
  apply powered_ne_X K hq
  apply Polynomial.zero_of_eval_zero
  intro x
  obtain ⟨y,h⟩ := ordinate hΔ x
  obtain ⟨_,hg⟩ := hf h
  rw [he,AddMonoidHom.id_apply] at hg
  rw [eval_sub,eval_pow,eval_X,sub_eq_zero]
  exact (Point.some.inj hg).1

lemma sum_degree (hf : Frobenius F q) (hΔ : W.Δ ≠ 0) (hq : 1 < q) :
    ∃ a : ℤ, HasDegree (F+AddMonoidHom.id W.Point) a := by
  have hg := hf.raw_model hq
  have hi : Coord.input.Models (AddMonoidHom.id W.Point) :=
    Coord.models_of_affine (fun h => Coord.input_at h)
  have hr := Coord.root_of_models hΔ hf.model hi.neg
    (D := sumRaw W q) (by rw [sub_neg_eq_add]; exact hg)
  have hd : (sumRaw W q).den ≠ 0 := pow_ne_zero _ (powered_ne_X K hq)
  have hp := hr.pole (powered_good (by omega)) Coord.good_input hd
  obtain ⟨A,ha,hf⟩ := hg.reduce hp hd
  exact ⟨A.num.natDegree,A,ha,hf,rfl⟩

lemma first_degrees (hf : Frobenius F q) (hΔ : W.Δ ≠ 0) (hq : 1 < q) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 2*(q+1) ∧
      HasDegree (F-AddMonoidHom.id W.Point) n ∧
      HasDegree (F+AddMonoidHom.id W.Point) (2*((q:ℤ)+1)-n) := by
  obtain ⟨a,ha⟩ := hf.sum_degree hΔ hq
  have hh := HasDegree.sub hΔ (hf.degree (by omega)) HasDegree.id ha
  have hp := hh.pos_of_ne hΔ (sub_ne_zero.mpr (hf.ne_id hΔ hq))
  have hz := ha.nonneg
  let n := (2*((q:ℤ)+1)-a).toNat
  have hn : (n:ℤ) = 2*((q:ℤ)+1)-a := Int.toNat_of_nonneg hp.le
  refine ⟨n,by omega,by omega,by rw [hn]; exact hh,?_⟩
  rw [hn,sub_sub_cancel]
  exact ha

end Frobenius
end ECSolve.Count
