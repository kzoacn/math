import ECIdentity.Uniqueness
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp

/-!
# Reconstructing a Weierstrass equation from a Ward identity

The distinguished point is the origin of the affine coordinates and has
horizontal tangent. Here a, r, s are the third, first and second coefficients
of this equation. No assumption on the characteristic occurs. In particular,
the two ordinates are recovered without division by two.
-/

noncomputable section

namespace ECSolve

open ECIdentity.Uniqueness WeierstrassCurve.Affine

variable {A K : Type*} [AddCommGroup A]

/-- The first four steps determine the curve when the second and third
steps are nonzero. Other entries may vanish, even on nonzero indices. -/
structure Frame (A K : Type*) [AddCommGroup A] [CommRing K] where
  W : A → K
  e : A
  a : K
  r : K
  s : K
  ha : a ≠ 0
  hs : s ≠ 0
  law : FullIdentity W
  origin : W 0 = 0
  odd : ∀ v, W (-v) = -W v
  one : W e = 1
  two : W (e+e) = a
  three : W (e+e+e) = s*a^2
  four : W (e+e+e+e) = a^4*(r*s-a)

namespace Frame

def ofLaw [Field K] (W : A → K) (e : A) (h : FullIdentity W)
    (hz : W 0 = 0) (hn : ∀ v, W (-v) = - W v) (he : W e = 1)
    (ha : W (e+e) ≠ 0) (hb : W (e+e+e) ≠ 0) : Frame A K where
  W := W
  e := e
  a := W (e+e)
  s := W (e+e+e) / (W (e+e))^2
  r := (W (e+e+e+e) + W (e+e)^5) / (W (e+e)^2 * W (e+e+e))
  ha := ha
  hs := div_ne_zero hb (pow_ne_zero 2 ha)
  law := h
  origin := hz
  odd := hn
  one := he
  two := rfl
  three := by field_simp
  four := by field_simp; ring

section Ring
variable [CommRing K] (F : Frame A K)

def curve : WeierstrassCurve.Affine K := ⟨F.r, F.s, F.a, 0, 0⟩

/-- The adjacent product, with a sign suitable for the horizontal coordinate. -/
def X (v : A) := -(F.W (v+F.e) * F.W (v-F.e))

/-- The two cubic numerators are distinct even in characteristic two. -/
def Y (v : A) := F.W (v+F.e+F.e) * F.W (v-F.e)^2
def Ybar (v : A) := F.W (v-F.e-F.e) * F.W (v+F.e)^2


theorem polar (u v : A) :
    F.W (u+v) * F.W (u-v) = F.X v * F.W u ^ 2 - F.X u * F.W v ^ 2 := by
  have h := F.law u v F.e 0
  simp only [add_zero, F.one, add_comm F.e u, show F.e - u = -(u - F.e) by abel, F.odd] at h
  unfold X
  linear_combination h

theorem somos (v : A) :
    F.W (v+F.e+F.e) * F.W (v-F.e-F.e) =
      F.a^2 * F.W (v+F.e) * F.W (v-F.e) - F.s * F.a^2 * F.W v ^ 2 := by
  have h := F.polar v (F.e+F.e)
  rw [X, X, F.three, add_sub_cancel_right, F.one, F.two,
    ← add_assoc, ← sub_sub] at h
  linear_combination h

theorem shifted (v : A) :
    F.a * F.W (v+F.e+F.e+F.e) * F.W (v-F.e-F.e) +
    F.a^4 * (F.r*F.s-F.a) * F.W (v+F.e) * F.W v -
    F.a * (F.s*F.a^2) * F.W (v+F.e+F.e) * F.W (v-F.e) = 0 := by
  have h := F.law v (F.e+F.e) F.e F.e
  rw [← add_assoc, ← sub_sub, F.two, F.one, F.four,
    add_sub_cancel_right, F.one, show F.e+v+F.e = v+F.e+F.e by abel,
    show F.e-v = -(v-F.e) by abel, F.odd, F.three] at h
  linear_combination h

/-- The trace identity follows by eliminating two of the five adjacent
products. It is valid also at a zero, including a multiple of the period. -/
theorem trace [IsDomain K] (v : A) :
    F.Y v + F.Ybar v = -F.a * F.r * F.X v * F.W v - F.a^2 * F.W v ^ 3 := by
  have h := F.somos (v+F.e)
  rw [add_sub_cancel_right] at h
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 F.ha) F.hs)
  unfold Y Ybar X
  linear_combination
    -F.W (v-F.e) * F.shifted v +
    F.a * F.W (v-F.e-F.e) * h +
    F.a^3 * F.W v * F.somos v

theorem norm (v : A) :
    F.Y v * F.Ybar v = -F.a^2 * (F.X v^3 + F.s * F.X v^2 * F.W v^2) := by
  unfold Y Ybar X
  linear_combination (F.W (v-F.e)^2 * F.W (v+F.e)^2) * F.somos v

theorem difference (v : A) :
    (F.Y v - F.Ybar v) * F.W v = F.a * F.W (v+v) := by
  have h := F.law (v+F.e) (v-F.e) F.e 0
  simp only [add_zero, F.one, show v+F.e+(v-F.e) = v+v by abel,
    show v+F.e-(v-F.e) = F.e+F.e by abel, F.two,
    sub_add_cancel, show F.e+(v+F.e) = v+F.e+F.e by abel,
    show F.e-(v+F.e) = -v by abel, F.odd] at h
  unfold Y Ybar
  linear_combination -h

theorem curve_homogeneous [IsDomain K] (v : A) :
    F.Y v ^ 2 + F.r * F.a * F.X v * F.W v * F.Y v + F.a^2 * F.Y v * F.W v ^ 3 =
      F.a^2 * (F.X v ^ 3 + F.s * F.X v ^ 2 * F.W v ^ 2) := by
  linear_combination F.Y v * F.trace v - F.norm v

end Ring

variable [Field K] (F : Frame A K)

def x (v : A) := F.X v / F.W v ^ 2
def y (v : A) := F.Y v / (F.a * F.W v ^ 3)

theorem equation (v : A) (hv : F.W v ≠ 0) : F.curve.Equation (F.x v) (F.y v) := by
  rw [equation_iff]
  simp only [curve, x, y, zero_mul, add_zero]
  have ha := F.ha
  field_simp
  linear_combination F.curve_homogeneous v

theorem twice (v : A) (hv : F.W v ≠ 0) :
    F.W (v+v) = (2*F.y v + F.r * F.x v + F.a) * F.W v ^ 4 := by
  unfold x y
  have ha := F.ha
  field_simp
  linear_combination -F.difference v - F.W v * F.trace v

theorem polar_affine (u v : A) (hu : F.W u ≠ 0) (hv : F.W v ≠ 0) :
    F.W (u+v) * F.W (u-v) = (F.x v - F.x u) * F.W u ^ 2 * F.W v ^ 2 := by
  unfold x
  field_simp
  linear_combination F.polar u v

end Frame
end ECSolve
