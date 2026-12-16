import ECSolve.CountCompose
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.Abel

/-!
# Degree certificates on geometric points

`HasDegree` carries the existence of a reduced polynomial model rather
than a choice of rational-map data. Composition multiplies degrees.
Differential addition constructs a certificate for the sum from those
for the summands and their difference.
-/

noncomputable section
namespace ECSolve.Count

open WeierstrassCurve WeierstrassCurve.Affine Polynomial Filter

variable {K : Type*} [Field K] {W : Affine K}

namespace Coord

variable {A B D : Coord K}

lemma Root.pole (h : Root W A B D) (ha : A.Good) (hb : B.Good) (hd : D.den ≠ 0) :
    D.den.degree < D.num.degree := by
  by_contra! hn
  have hdz := degree_ne_bot.mpr hd
  have h₁ := mul_lt' (degree_middle W ha hb) hn hdz
  have h₂ := mul_lt' (degree_last ha hb) hn hdz
  have h₃ := sub_lt (mul_lt' h₁ (le_refl _) hdz) (mul_lt' h₂ hn hdz)
  have he : middle W A B * D.num * D.den - last A B * D.num * D.num =
      prod W A B * D.den * D.den := by
    unfold Root at h
    linear_combination -h
  rw [he,degree_mul,degree_mul,degree_prod W ha hb] at h₃
  exact (lt_irrefl _ h₃)

lemma cancel_rep {x z c : K} {P : W.Point} (hp : Represents (c*x) (c*z) P) (hc : c ≠ 0) :
    Represents x z P := by
  have h := hp.scale (inv_ne_zero hc)
  rwa [inv_mul_cancel_left₀ hc,inv_mul_cancel_left₀ hc] at h

variable [DecidableEq K] {f : W.Point →+ W.Point}

lemma Models.reduce (h : D.Models f) (hp : D.den.degree < D.num.degree) (hd : D.den ≠ 0) :
    ∃ A : Coord K, A.Good ∧ A.Models f := by
  let d := GCDMonoid.gcd D.num D.den
  let A : Coord K := ⟨D.num/d,D.den/d⟩
  have hne : d ≠ 0 := gcd_ne_zero_of_right hd
  have he : d*A.num = D.num := EuclideanDomain.mul_div_cancel' hne (gcd_dvd_left _ _)
  have hz : d*A.den = D.den := EuclideanDomain.mul_div_cancel' hne (gcd_dvd_right _ _)
  refine ⟨A,⟨?_,isCoprime_div_gcd_div_gcd hd⟩,?_⟩
  · rw [← hz,← he,degree_mul,degree_mul] at hp
    exact (WithBot.add_lt_add_iff_left (degree_ne_bot.mpr hne)).mp hp
  apply (h.and (cofinite_eval_px hne)).mono
  rintro P ⟨hu,hv⟩
  unfold At at hu
  rw [← he,← hz,eval_mul,eval_mul] at hu
  exact cancel_rep hu hv

end Coord

variable [DecidableEq K] {f g : W.Point →+ W.Point} {a b c : ℤ}

def HasDegree (f : W.Point →+ W.Point) (d : ℤ) : Prop :=
  ∃ A : Coord K, A.Good ∧ A.Models f ∧ (A.num.natDegree : ℤ) = d

namespace HasDegree

lemma nonneg (hf : HasDegree f a) : 0 ≤ a := by
  obtain ⟨_,_,_,rfl⟩ := hf
  exact Int.natCast_nonneg _

lemma neg (hf : HasDegree f a) : HasDegree (-f) a := by
  obtain ⟨A,ha,hf,e⟩ := hf
  exact ⟨A,ha,hf.neg,e⟩

lemma id : HasDegree (AddMonoidHom.id W.Point) 1 :=
  ⟨Coord.input,Coord.good_input,Coord.models_of_affine (fun h => Coord.input_at h),
    by simp [Coord.input]⟩

lemma zero : HasDegree (0 : W.Point →+ W.Point) 0 :=
  ⟨Coord.origin,Coord.good_origin,Coord.models_of_affine (fun _ => Coord.origin_at _),
    by simp [Coord.origin]⟩

variable [IsAlgClosed K]

lemma eq_zero (hΔ : W.Δ ≠ 0) (hf : HasDegree f 0) : f = 0 := by
  obtain ⟨A,ha,hf,he⟩ := hf
  have hz := ha.den_eq_zero (by omega)
  letI := infinite_points hΔ
  apply cofinite_zero_hom
  apply hf.mono
  intro P hp
  exact (Represents.zero_iff hp).mp (by rw [hz,eval_zero])

lemma pos_of_ne (hΔ : W.Δ ≠ 0) (hf : HasDegree f a) (hn : f ≠ 0) : 0 < a :=
  hf.nonneg.lt_of_ne fun he => hn (eq_zero hΔ (he.symm ▸ hf))

lemma comp (hf : HasDegree f a) (hg : HasDegree g b) (hb : 0 < b) :
    HasDegree (f.comp g) (a*b) := by
  obtain ⟨A,ha,hf,rfl⟩ := hf
  obtain ⟨B,hg,hm,rfl⟩ := hg
  have hn : B.den ≠ 0 := fun h => by rw [hg.num_degree_zero h] at hb; omega
  refine ⟨A.comp B,Coord.good_comp ha hg hn,hf.comp hm ha hg hn,?_⟩
  rw [Coord.comp_size ha hg hn,Nat.cast_mul]

lemma add (hΔ : W.Δ ≠ 0) (hf : HasDegree f a) (hg : HasDegree g b)
    (hd : HasDegree (f-g) c) :
    HasDegree (f+g) (2*(a+b)-c) := by
  obtain ⟨A,ha,hf,rfl⟩ := hf
  obtain ⟨B,hb,hg,rfl⟩ := hg
  obtain ⟨D,hd,hm,rfl⟩ := hd
  have hs := Coord.step_models hΔ hf hg hm hd
  refine ⟨_,hs.good hΔ ha hb hd,hs.models hf hg hm,?_⟩
  have e := hs.size ha hb hd
  omega

lemma sub (hΔ : W.Δ ≠ 0) (hf : HasDegree f a) (hg : HasDegree g b)
    (hd : HasDegree (f+g) c) :
    HasDegree (f-g) (2*(a+b)-c) := by
  rw [sub_eq_add_neg]
  exact add hΔ hf hg.neg (by rw [sub_neg_eq_add]; exact hd)

lemma twice (hΔ : W.Δ ≠ 0) (hf : HasDegree f a) :
    HasDegree (f+f) (4*a) := by
  rw [show 4*a = 2*(a+a)-0 by ring]
  exact add hΔ hf hf (by rw [sub_self]; exact zero)

lemma line_nat (hΔ : W.Δ ≠ 0) (hf : HasDegree f a) (hg : HasDegree g b)
    (hp : HasDegree (f+g) c) (n : ℕ) :
    HasDegree (f+n•g) (a+n*(c-a-b)+(n:ℤ)^2*b) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using hf
  | one => simpa [show a + (c - a - b) + b = c by ring] using hp
  | more n ih jh =>
    have h := add hΔ jh hg (c := a+n*(c-a-b)+(n:ℤ)^2*b) (by
      rw [add_nsmul,one_smul,← add_assoc,add_sub_cancel_right]
      exact ih)
    rw [show f+(n+2)•g = f+(n+1)•g+g by rw [add_nsmul _ (n+1) 1,one_smul,add_assoc]]
    convert h using 1
    push_cast
    ring

lemma line (hΔ : W.Δ ≠ 0) (hf : HasDegree f a) (hg : HasDegree g b)
    (hp : HasDegree (f+g) c) (n : ℤ) :
    HasDegree (f+n•g) (a+n*(c-a-b)+n^2*b) := by
  obtain ⟨k,rfl|rfl⟩ := n.eq_nat_or_neg
  · rw [natCast_zsmul]
    exact line_nat hΔ hf hg hp k
  · rw [neg_smul,← smul_neg,natCast_zsmul]
    have hm := sub hΔ hf hg hp
    rw [sub_eq_add_neg] at hm
    convert line_nat hΔ hf hg.neg hm k using 1
    ring

end HasDegree
end ECSolve.Count
