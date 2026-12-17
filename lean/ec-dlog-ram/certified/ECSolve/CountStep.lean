import ECSolve.CountForm

/-!
# Differential addition as two exact polynomial divisions

The sum can be recovered from the difference even at a zero of the
difference numerator. We perform the divisions in the polynomial ring
before evaluating. This is important at the torsion points.
-/

noncomputable section
namespace ECSolve.Count.Coord

open Polynomial WeierstrassCurve WeierstrassCurve.Affine Filter

variable {K : Type*} [Field K] {W : Affine K}

/-- Given the coordinates of two points and their difference,
compute those of the sum. -/
def step (W : Affine K) (A B D : Coord K) : Coord K :=
  let u := prod W A B / D.num
  ⟨u,(middle W A B - D.den*u) / D.num⟩

def Root (W : Affine K) (A B D : Coord K) : Prop :=
  prod W A B * D.den^2 - middle W A B * D.num * D.den + last A B * D.num^2 = 0

structure Factors (W : Affine K) (A B D S : Coord K) : Prop where
  top : prod W A B = D.num * S.num
  mid : middle W A B = D.num * S.den + D.den * S.num
  bot : last A B = D.den * S.den

variable {A B D S : Coord K}

lemma factor_step (hd : D.Good) (he : Root W A B D) :
    Factors W A B D (step W A B D) := by
  unfold Root at he
  have h₁ : D.num ∣ prod W A B := by
    apply hd.cop.pow_right (n := 2) |>.dvd_of_dvd_mul_right
    refine ⟨middle W A B * D.den - last A B * D.num,?_⟩
    linear_combination he
  have ha : prod W A B = D.num * (step W A B D).num :=
    (EuclideanDomain.mul_div_cancel' hd.num_ne h₁).symm
  have h₂ : (middle W A B - D.den*(step W A B D).num)*D.den = D.num * last A B := by
    apply mul_left_cancel₀ hd.num_ne
    rw [ha] at he
    linear_combination -he
  have hb : D.num ∣ middle W A B - D.den*(step W A B D).num :=
    hd.cop.dvd_of_dvd_mul_right ⟨last A B,h₂⟩
  have hu : D.num*(step W A B D).den = middle W A B - D.den*(step W A B D).num :=
    EuclideanDomain.mul_div_cancel' hd.num_ne hb
  refine ⟨ha,by rw [hu,sub_add_cancel],?_⟩
  apply mul_left_cancel₀ hd.num_ne
  rw [← hu] at h₂
  linear_combination -h₂

lemma Factors.pole (hs : Factors W A B D S) (ha : A.Good) (hb : B.Good) (hd : D.Good) :
    S.den.degree < S.num.degree := by
  have hn : S.num ≠ 0 := by
    intro he
    exact prod_ne W ha hb (by rw [hs.top,he,mul_zero])
  have h₁ := (degree_middle W ha hb).trans_eq (degree_prod W ha hb).symm
  rw [hs.top,degree_mul] at h₁
  have h₂ := mul_lt' hd.pole (le_refl S.num.degree) (degree_ne_bot.mpr hn)
  have h₃ := sub_lt h₁ h₂
  rw [hs.mid,add_sub_cancel_right,degree_mul] at h₃
  exact (WithBot.add_lt_add_iff_left (degree_ne_bot.mpr hd.num_ne)).mp h₃

lemma Factors.size (hs : Factors W A B D S) (ha : A.Good) (hb : B.Good) (hd : D.Good) :
    D.num.natDegree + S.num.natDegree = 2*(A.num.natDegree + B.num.natDegree) := by
  have hn : S.num ≠ 0 := degree_ne_bot.mp (ne_bot_of_gt (hs.pole ha hb hd))
  rw [← natDegree_prod W ha hb,hs.top,natDegree_mul hd.num_ne hn]

lemma Factors.good [IsAlgClosed K] (hs : Factors W A B D S) (hΔ : W.Δ ≠ 0)
    (ha : A.Good) (hb : B.Good) (hd : D.Good) : S.Good := by
  refine ⟨hs.pole ha hb hd,coprime_of_eval_ne ?_⟩
  rintro x ⟨hn,hz⟩
  apply k_nonzero hΔ (coprime_eval_ne ha.cop x) (coprime_eval_ne hb.cop x)
  rw [← eval_prod,← eval_middle,← eval_last,hs.top,hs.mid,hs.bot]
  simp [hn,hz]

variable [DecidableEq K]

lemma at_both {P Q : W.Point} {x : K} (ha : A.At x P) (hb : B.At x Q) :
    Both ((prod W A B).eval x) ((middle W A B).eval x) ((last A B).eval x) (P+Q) (P-Q) := by
  rw [eval_prod,eval_middle,eval_last]
  exact both_kummer ha hb

lemma Factors.at_sum (hs : Factors W A B D S) {P Q : W.Point} {x : K}
    (ha : A.At x P) (hb : B.At x Q) (hd : D.At x (P-Q)) : S.At x (P+Q) := by
  apply (at_both ha hb).cancel hd
  · rw [hs.top,eval_mul]
  · rw [hs.mid,eval_add,eval_mul,eval_mul]
  · rw [hs.bot,eval_mul]

/-- A cofinite model suffices for the degree computation. -/
def Models (A : Coord K) (f : W.Point →+ W.Point) : Prop :=
  ∀ᶠ P in cofinite, A.At (px P) (f P)

lemma models_of_affine {f : W.Point →+ W.Point}
    (h : ∀ {x y} (hp : W.Nonsingular x y), A.At x (f (.some _ _ hp))) :
    A.Models f := by
  apply (eventually_cofinite_ne (0 : W.Point)).mono
  rintro (_ | ⟨x,y,hp⟩) hn
  · exact (hn rfl).elim
  exact h hp

lemma Models.neg {f : W.Point →+ W.Point} (h : A.Models f) : A.Models (-f) :=
  h.mono fun _ hp => hp.neg

lemma root_of_models [IsAlgClosed K] (hΔ : W.Δ ≠ 0) {f g : W.Point →+ W.Point}
    (ha : A.Models f) (hb : B.Models g) (hd : D.Models (f-g)) : Root W A B D := by
  apply cofinite_zero_poly hΔ
  apply (ha.and (hb.and hd)).mono
  rintro P ⟨h₁,h₂,h₃⟩
  simp only [eval_add,eval_sub,eval_mul,eval_pow]
  exact (at_both h₁ h₂).root h₃

lemma Factors.models (hs : Factors W A B D S) {f g : W.Point →+ W.Point}
    (ha : A.Models f) (hb : B.Models g) (hd : D.Models (f-g)) : S.Models (f+g) :=
  (ha.and (hb.and hd)).mono fun _ h => hs.at_sum h.1 h.2.1 h.2.2

lemma step_models [IsAlgClosed K] (hΔ : W.Δ ≠ 0) {f g : W.Point →+ W.Point}
    (ha : A.Models f) (hb : B.Models g) (hd : D.Models (f-g)) (hg : D.Good) :
    Factors W A B D (step W A B D) :=
  factor_step hg (root_of_models hΔ ha hb hd)

end ECSolve.Count.Coord
