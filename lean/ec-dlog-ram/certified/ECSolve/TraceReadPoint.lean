import ECSolve.TraceReadRatio

/-!
# Symbolic affine formulas valid in all characteristics

All intermediate multiples are affine. The formulas use formal fractions,
so a prior field factorization of the coefficient algebra is unnecessary.
-/

namespace ECSolve.TraceRead

open WeierstrassCurve WeierstrassCurve.Affine

structure XY {K : Type*} [Field K] (S : Surface K) where
  x : Ratio S
  y : Ratio S

variable {K : Type*} [Field K] {S : Surface K} {L : Type*} [Field L] [Algebra K L]

namespace XY

open Ratio

def load (A : XY S) : XY S := ⟨A.x.load,A.y.load⟩
def cost (A : XY S) := A.x.cost + A.y.cost

def ofCells (x y : Cell S) : XY S := ⟨ofCell x,ofCell y⟩

def start : XY S := ofCells Cell.varX Cell.varY

inductive Reps (P : Sample S L) (strict : Bool) (A : XY S) : (S.curve L).Point → Prop
  | affine {x y : L} (h : (S.curve L).Nonsingular x y)
    (hx : Shows P strict A.x x) (hy : Shows P strict A.y y) : Reps P strict A (.some x y h)

variable {P : Sample S L} {b : Bool} {A B : XY S} {Q R : (S.curve L).Point}

theorem reps_ofCells (P : Sample S L) (x y : Cell S) {u v : L}
    (hx : Cell.ev P x = u) (hy : Cell.ev P y = v) (h : (S.curve L).Nonsingular u v) :
    Reps P true (ofCells x y) (.some u v h) := by
  subst u v
  exact .affine h (shows_ofCell _ _ _) (shows_ofCell _ _ _)

theorem reps_start (P : Sample S L) : Reps P true start P.pt :=
  reps_ofCells P _ _ (Cell.ev_varX P) (Cell.ev_varY P) P.point

theorem Reps.ne (ha : Reps P b A Q) : Q ≠ 0 := by
  cases ha with
  | affine h _ _ => exact Point.some_ne_zero h

theorem Reps.weaken (ha : Reps P true A Q) (b : Bool) : Reps P b A Q := by
  cases ha with
  | affine h hx hy => exact .affine h (hx.weaken b) (hy.weaken b)

theorem Reps.load (ha : Reps P b A Q) : Reps P b A.load Q := by
  cases ha with
  | affine h hx hy => exact .affine h hx.load hy.load

variable [DecidableEq K]

def first (q : ℕ) : XY S := ofCells (Cell.varX.power q) (Cell.varY.power q)

def second (q : ℕ) : XY S :=
  ofCells ((Cell.varX.power q).power q) ((Cell.varY.power q).power q)

def negY (x y : Ratio S) : Ratio S :=
  co (0 : K) - y - co S.W.a₁ * x - co S.W.a₃

def neg (A : XY S) : XY S := ⟨A.x, negY A.x A.y⟩

def secant (A B : XY S) : Ratio S := (A.y - B.y) / (A.x - B.x)

def tangent (A : XY S) : Ratio S :=
  (co (3 : K) * (A.x * A.x) + co (2 : K) * co S.W.a₂ * A.x + co S.W.a₄ -
    co S.W.a₁ * A.y) / (A.y - negY A.x A.y)

def lineX (A B : XY S) (m : Ratio S) : Ratio S :=
  m * m + co S.W.a₁ * m - co S.W.a₂ - A.x - B.x

def line (A B : XY S) (m : Ratio S) : XY S :=
  let x := lineX A B m
  ⟨x, negY x (m * (x - A.x) + A.y)⟩

def chord (A B : XY S) : XY S := line A B (secant A B)
def double (A : XY S) : XY S := line A A A.tangent

def matchesAt (P : Sample S L) (A B : XY S) : Prop :=
  Cell.ev P (cross A.x B.x) = 0 ∧ Cell.ev P (cross A.y B.y) = 0

def same (A B : XY S) : Run Bool :=
  let x := A.x.same B.x
  let y := A.y.same B.y
  ⟨x.val && y.val, x.cost + y.cost + 4⟩

theorem shows_negY {x y : L} {r t : Ratio S} (hx : Shows P b r x) (hy : Shows P b t y) :
    Shows P b (negY r t) ((S.curve L).negY x y) := by
  have h := (((shows_co P b (0 : K)).sub hy).sub
    ((shows_co P b S.W.a₁).mul hx)).sub (shows_co P b S.W.a₃)
  rw [map_zero, zero_sub] at h
  exact h

theorem Reps.neg (ha : Reps P b A Q) : Reps P b A.neg (-Q) := by
  cases ha with
  | affine h hx hy => exact .affine ((nonsingular_neg ..).mpr h) hx (shows_negY hx hy)

theorem Reps.x_iff (ha : Reps P true A Q) (hb : Reps P true B R) :
    Cell.ev P (cross A.x B.x) = 0 ↔ Q = R ∨ Q = -R := by
  cases ha with
  | affine h hx _ =>
    cases hb with
    | affine k hy _ => exact (hx.cross_iff hy).trans Point.X_eq_iff

theorem Reps.matches_iff (ha : Reps P true A Q) (hb : Reps P true B R) :
    matchesAt P A B ↔ Q = R := by
  cases ha with
  | affine _ hx hy =>
    cases hb with
    | affine _ hx' hy' =>
      rw [matchesAt, hx.cross_iff hx', hy.cross_iff hy', Point.some.injEq]

theorem Reps.matches (ha : Reps P b A Q) (hb : Reps P b B Q) : matchesAt P A B := by
  cases ha with
  | affine _ hx hy =>
    cases hb with
    | affine _ hx' hy' => exact ⟨hx.cross_zero hx', hy.cross_zero hy'⟩

theorem same_iff (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L] [DecidableEq L]
    (hΔ : S.W.Δ ≠ 0) (h₂ : ∀ P : Sample S L, P.pt + P.pt ≠ 0) (A B : XY S) :
    (same A B).val = true ↔ ∀ P : Sample S L, matchesAt P A B := by
  simp only [same, Bool.and_eq_true, Ratio.same_iff L hΔ h₂, matchesAt, forall_and]

variable [DecidableEq L]

theorem reps_line {x₁ y₁ x₂ y₂ : L} {m : Ratio S}
    {h₁ : (S.curve L).Nonsingular x₁ y₁} {h₂ : (S.curve L).Nonsingular x₂ y₂}
    (hx : Shows P b A.x x₁) (hy : Shows P b A.y y₁) (hx' : Shows P b B.x x₂)
    (hm : Shows P b m ((S.curve L).slope x₁ x₂ y₁ y₂))
    (hne : Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂ ≠ 0) :
    Reps P b (line A B m) (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂) := by
  have hv : ¬(x₁ = x₂ ∧ y₁ = (S.curve L).negY x₂ y₂) :=
    fun h => hne (Point.add_of_Y_eq h.1 h.2)
  rw [Point.add_some hv]
  let s := (S.curve L).slope x₁ x₂ y₁ y₂
  have hxa : Shows P b (lineX A B m) ((S.curve L).addX x₁ x₂ s) := by
    rw [addX, sq]
    exact ((((hm.mul hm).add ((shows_co P b S.W.a₁).mul hm)).sub
      (shows_co P b S.W.a₂)).sub hx).sub hx'
  exact .affine _ hxa (shows_negY hxa ((hm.mul (hxa.sub hx)).add hy))

theorem Reps.chord (ha : Reps P true A Q) (hb : Reps P true B R)
    (hne : Q + R ≠ 0) (hd : b = true → Q ≠ R) :
    Reps P b (A.chord B) (Q + R) := by
  cases ha with
  | @affine x₁ y₁ h₁ hx hy =>
    cases hb with
    | @affine x₂ y₂ h₂ hx' hy' =>
      have hh : x₁ = x₂ → Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ :=
        fun h => (Point.X_eq_iff.mp h).resolve_right (mt add_eq_zero_iff_eq_neg.mpr hne)
      apply reps_line (hx.weaken b) (hy.weaken b) (hx'.weaken b) _ hne
      apply ((hy.weaken b).sub (hy'.weaken b)).quot ((hx.weaken b).sub (hx'.weaken b))
      · by_cases he : x₁ = x₂
        · have hyy := hh he
          rw [Point.some.injEq] at hyy
          rw [he,hyy.2,sub_self,sub_self,mul_zero]
        rw [slope_of_X_ne he, div_mul_cancel₀ _ (sub_ne_zero.mpr he)]
      exact fun ht => sub_ne_zero.mpr (mt hh (hd ht))

theorem Reps.double (ha : Reps P true A Q) (hne : Q + Q ≠ 0) :
    Reps P true A.double (Q + Q) := by
  cases ha with
  | @affine x y h hx hy =>
    have ht : y ≠ (S.curve L).negY x y := fun he => hne (Point.add_self_of_Y_eq he)
    apply reps_line hx hy hx _ hne
    rw [slope_of_Y_ne rfl ht, sq]
    have h₃ := shows_co P true (3 : K)
    have h₂ := shows_co P true (2 : K)
    rw [map_ofNat] at h₃ h₂
    exact ((((h₃.mul (hx.mul hx)).add ((h₂.mul (shows_co P true S.W.a₂)).mul hx)).add
      (shows_co P true S.W.a₄)).sub ((shows_co P true S.W.a₁).mul hy)).div
        (hy.sub (shows_negY hx hy)) (sub_ne_zero.mpr ht)

end XY
end ECSolve.TraceRead
