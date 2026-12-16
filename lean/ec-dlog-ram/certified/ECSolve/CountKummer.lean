import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symmetric coordinates for a sum and a difference

All formulas are integral in the five Weierstrass coefficients. In particular
the special cases include a point equal to its negative in characteristic two.
-/

noncomputable section

namespace ECSolve.Count

open WeierstrassCurve WeierstrassCurve.Affine

variable {R : Type*} [CommRing R]

/-- The leading coefficient of the symmetric pair, with sign convention
`(X₁ T + Z₁)(X₂ T + Z₂)`. -/
def k₁₁ (W : WeierstrassCurve R) (x z u w : R) : R :=
  (x*u)^2 - W.b₄*(x*u)*(z*w) - W.b₆*(x*w+z*u)*(z*w) - W.b₈*(z*w)^2

def k₁₂ (W : WeierstrassCurve R) (x z u w : R) : R :=
  2*(x*u)*(x*w+z*u) + W.b₂*(x*u)*(z*w) + W.b₄*(x*w+z*u)*(z*w) + W.b₆*(z*w)^2

def k₂₂ (x z u w : R) : R := (x*w-z*u)^2

def rhs (W : WeierstrassCurve R) (x : R) : R :=
  x^3 + W.a₂*x^2 + W.a₄*x + W.a₆

def lin (W : WeierstrassCurve R) (x : R) : R := W.a₁*x + W.a₃

def chord (W : WeierstrassCurve R) (x u : R) : R :=
  x*u*(x+u) + 2*W.a₂*x*u + W.a₄*(x+u) + 2*W.a₆

def sec (W : WeierstrassCurve R) (x y u v : R) : R :=
  chord W x u - lin W u*y - (2*y + lin W x)*v

variable {K : Type*} [Field K] {W : Affine K}

def px (P : W.Point) : K := P.xRep 0
def pz (P : W.Point) : K := P.xRep 1

@[simp] lemma px_zero : px (0 : W.Point) = 1 := rfl
@[simp] lemma pz_zero : pz (0 : W.Point) = 0 := rfl
@[simp] lemma px_some {x y : K} (h : W.Nonsingular x y) : px (.some x y h) = x := rfl
@[simp] lemma pz_some {x y : K} (h : W.Nonsingular x y) : pz (.some x y h) = 1 := rfl
@[simp] lemma px_neg (P : W.Point) : px (-P) = px P := by rw [px,Point.xRep_neg]; rfl
@[simp] lemma pz_neg (P : W.Point) : pz (-P) = pz P := by rw [pz,Point.xRep_neg]; rfl

def Represents (x z : K) (P : W.Point) : Prop :=
  ∃ c : K, c ≠ 0 ∧ x = c * px P ∧ z = c * pz P

lemma represents_x (P : W.Point) : Represents (px P) (pz P) P :=
  ⟨1,one_ne_zero,(one_mul _).symm,(one_mul _).symm⟩

@[simp] lemma represents_zero {x z : K} : Represents x z (0 : W.Point) ↔ x ≠ 0 ∧ z = 0 := by
  simp [Represents]

@[simp] lemma represents_some {a b x y : K} (h : W.Nonsingular x y) :
    Represents a b (.some x y h) ↔ b ≠ 0 ∧ a = b*x := by
  simp [Represents]

lemma Represents.neg {x z : K} {P : W.Point} (hp : Represents x z P) :
    Represents x z (-P) := by simpa only [Represents,px_neg,pz_neg] using hp

lemma Represents.zero_iff {a b : K} {P : W.Point} (hp : Represents a b P) : b = 0 ↔ P = 0 := by
  cases P with
  | zero => exact iff_of_true (represents_zero.mp hp).2 rfl
  | some _ _ h => exact iff_of_false (represents_some h |>.mp hp).1 (Point.some_ne_zero _)

lemma Represents.scale {x z : K} {P : W.Point} (hp : Represents x z P) {a : K} (ha : a ≠ 0) :
    Represents (a*x) (a*z) P := by
  obtain ⟨b,hb,rfl,rfl⟩ := hp
  exact ⟨a*b,mul_ne_zero ha hb,(mul_assoc ..).symm,(mul_assoc ..).symm⟩

/-- Projective coordinates on the symmetric square of the projective line. -/
def Both (a b c : K) (P Q : W.Point) : Prop :=
  ∃ k : K, k ≠ 0 ∧ a = k*(px P*px Q) ∧
    b = k*(px P*pz Q + pz P*px Q) ∧ c = k*(pz P*pz Q)

lemma Both.symm {a b c : K} {P Q : W.Point} (h : Both a b c P Q) : Both a b c Q P := by
  obtain ⟨k,hk,rfl,rfl,rfl⟩ := h
  refine ⟨k,hk,?_,?_,?_⟩ <;> ring

lemma Both.scale {a b c : K} {P Q : W.Point} (h : Both a b c P Q) {s : K} (hs : s ≠ 0) :
    Both (s*a) (s*b) (s*c) P Q := by
  obtain ⟨k,hk,rfl,rfl,rfl⟩ := h
  exact ⟨s*k,mul_ne_zero hs hk,(mul_assoc ..).symm,(mul_assoc ..).symm,(mul_assoc ..).symm⟩

lemma Both.nonzero {a b c : K} {P Q : W.Point} (h : Both a b c P Q) :
    ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
  obtain ⟨k,hk,rfl,rfl,rfl⟩ := h
  cases P <;> cases Q <;> simp [← Point.zero_def,hk]

lemma Both.root {a b c x z : K} {P Q : W.Point}
    (h : Both a b c P Q) (hq : Represents x z Q) :
    a*z^2 - b*x*z + c*x^2 = 0 := by
  obtain ⟨k,_,rfl,rfl,rfl⟩ := h
  obtain ⟨l,_,rfl,rfl⟩ := hq
  ring

lemma Both.cancel {a b c x z u w : K} {P Q : W.Point}
    (h : Both a b c P Q) (hq : Represents x z Q)
    (ha : a = x*u) (hb : b = x*w+z*u) (hc : c = z*w) : Represents u w P := by
  obtain ⟨k,hk,rfl,rfl,rfl⟩ := h
  obtain ⟨l,hl,rfl,rfl⟩ := hq
  refine ⟨k/l,div_ne_zero hk hl,?_,?_⟩
  · cases Q with
    | zero =>
      simp only [← Point.zero_def,px_zero,mul_one] at ha
      field_simp
      linear_combination -ha
    | some x _ h =>
      simp only [px_some,pz_some,mul_one] at hb hc
      field_simp
      linear_combination -hb + x * hc
  · cases Q with
    | zero =>
      simp only [← Point.zero_def,px_zero,pz_zero,mul_zero,mul_one,zero_mul,zero_add] at hb
      field_simp
      linear_combination -hb
    | some _ _ h =>
      simp only [pz_some,mul_one] at hc
      field_simp
      linear_combination -hc

lemma equation_short {x y : K} (h : W.Equation x y) :
    y^2 + lin W x*y = rhs W x := by
  rw [equation_iff] at h
  unfold lin rhs
  linear_combination h

private lemma sec_mul_aux (x y u v : K) :
    sec W x y u v * sec W x y u (W.negY u v) =
    (chord W x u)^2 + chord W x u * lin W x * lin W u -
      (y^2 + lin W x*y)*(lin W u)^2 -
      (4*(y^2+lin W x*y)+(lin W x)^2)*(v^2+lin W u*v) := by
  have eq : W.negY u v = -v - lin W u := by rw [negY,lin]; ring
  rw [eq]
  unfold sec
  ring

set_option maxHeartbeats 800000 in
private lemma sec_mul {x y u v : K} (h : W.Equation x y) (g : W.Equation u v) :
    sec W x y u v * sec W x y u (W.negY u v) = k₁₁ W x 1 u 1 * (x-u)^2 := by
  rw [sec_mul_aux,equation_short h,equation_short g]
  unfold chord rhs lin k₁₁ b₄ b₆ b₈
  ring

private lemma sec_add (x y u v : K) :
    sec W x y u v + sec W x y u (W.negY u v) = k₁₂ W x 1 u 1 := by
  unfold sec negY lin chord k₁₂ b₂ b₄ b₆
  ring

variable [DecidableEq K]

lemma sec_eq {x y u v : K} (h : W.Equation x y) (g : W.Equation u v) (hx : x ≠ u) :
    sec W x y u v = (x-u)^2 * W.addX x u (W.slope x u y v) := by
  rw [slope_of_X_ne hx,addX]
  have h0 := sub_ne_zero.mpr hx
  field_simp
  unfold sec chord lin
  rw [equation_iff] at h g
  linear_combination -h - g

private lemma both_distinct {x y u v : K} (h : W.Nonsingular x y) (g : W.Nonsingular u v)
    (hx : x ≠ u) :
    Both (k₁₁ W x 1 u 1) (k₁₂ W x 1 u 1) (k₂₂ x 1 u 1)
      (.some x y h + .some u v g) (.some x y h - .some u v g) := by
  have ha := sec_add (W := W) x y u v
  have hm := sec_mul h.1 g.1
  rw [sec_eq h.1 g.1 hx,sec_eq h.1 ((equation_neg ..).mpr g.1) hx] at ha hm
  rw [sub_eq_add_neg,Point.neg_some,Point.add_of_X_ne hx,Point.add_of_X_ne hx]
  have hn := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  refine ⟨(x-u)^2,hn,?_,?_,?_⟩
  · simp only [px_some]
    apply mul_right_cancel₀ hn
    linear_combination -hm
  · simp only [px_some,pz_some]
    linear_combination -ha
  · simp [k₂₂]

omit [DecidableEq K] in
private lemma diag₁ {x y : K} (h : W.Equation x y) :
    k₁₁ W x 1 x 1 = (3*x^2 + 2*W.a₂*x + W.a₄ - W.a₁*y)^2 +
      W.a₁*(3*x^2 + 2*W.a₂*x + W.a₄ - W.a₁*y)*(y-W.negY x y) -
      (W.a₂+2*x)*(y-W.negY x y)^2 := by
  rw [equation_iff] at h
  unfold k₁₁ negY b₄ b₆ b₈
  linear_combination (W.a₁^2 + 4*W.a₂ + 8*x)*h

omit [DecidableEq K] in
private lemma diag₂ {x y : K} (h : W.Equation x y) :
    k₁₂ W x 1 x 1 = (y-W.negY x y)^2 := by
  rw [equation_iff] at h
  unfold k₁₂ negY b₂ b₄ b₆
  linear_combination -4*h

private lemma both_diag {x y : K} (h : W.Nonsingular x y) :
    Both (k₁₁ W x 1 x 1) (k₁₂ W x 1 x 1) (k₂₂ x 1 x 1)
      (.some x y h + .some x y h) (.some x y h - .some x y h) := by
  rw [sub_self,diag₁ h.1,diag₂ h.1]
  by_cases hy : y = W.negY x y
  · have h0 := (nonsingular_iff .. |>.mp h).2.resolve_right (not_not.mpr hy)
    have hn := pow_ne_zero 2 (sub_ne_zero.mpr h0.symm)
    rw [Point.add_self_of_Y_eq hy,sub_eq_zero.mpr hy]
    refine ⟨_,hn,?_,?_,?_⟩ <;> simp [k₂₂]
  · rw [Point.add_self_of_Y_ne hy]
    have hn := sub_ne_zero.mpr hy
    refine ⟨_,pow_ne_zero 2 hn,?_,?_,?_⟩
    · simp only [px_some,px_zero,mul_one,slope_of_Y_ne rfl hy,addX]
      field_simp
      ring
    · simp
    · simp [k₂₂]

lemma both_x (P Q : W.Point) :
    Both (k₁₁ W (px P) (pz P) (px Q) (pz Q)) (k₁₂ W (px P) (pz P) (px Q) (pz Q))
      (k₂₂ (px P) (pz P) (px Q) (pz Q)) (P+Q) (P-Q) := by
  cases P with
  | zero =>
    refine ⟨1,one_ne_zero,?_,?_,?_⟩ <;>
      simp only [← Point.zero_def,zero_add,zero_sub,px_neg,pz_neg,px_zero,pz_zero,k₁₁,k₁₂,k₂₂] <;>
      ring
  | some x y h =>
    cases Q with
    | zero =>
      refine ⟨1,one_ne_zero,?_,?_,?_⟩ <;>
        simp only [← Point.zero_def,add_zero,sub_zero,px_zero,pz_zero,k₁₁,k₁₂,k₂₂] <;> ring
    | some u v g =>
      by_cases hx : x = u
      · rcases (Point.X_eq_iff (h₁ := h) (h₂ := g)).mp hx with hp|hp
        · rw [hp]
          exact both_diag g
        · have hq : Point.some _ _ g = -Point.some _ _ h := by rw [hp,neg_neg]
          rw [hq,px_neg,pz_neg,← sub_eq_add_neg,sub_neg_eq_add]
          exact (both_diag h).symm
      exact both_distinct h g hx

lemma both_kummer {P Q : W.Point} {x z u w : K} (hp : Represents x z P)
    (hq : Represents u w Q) :
    Both (k₁₁ W x z u w) (k₁₂ W x z u w) (k₂₂ x z u w) (P+Q) (P-Q) := by
  obtain ⟨r,hr,rfl,rfl⟩ := hp
  obtain ⟨s,hs,rfl,rfl⟩ := hq
  convert (both_x P Q).scale (pow_ne_zero 2 (mul_ne_zero hr hs)) using 1 <;>
    simp only [k₁₁,k₁₂,k₂₂] <;> ring

end ECSolve.Count
