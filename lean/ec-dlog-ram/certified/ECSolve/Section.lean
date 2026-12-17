import ECSolve.Frame

/-!
# A second marked section over an integral domain

Its ordinate is recovered from a single neighboring value and the inverse
of the vertical derivative of the anchor. The equation and the derivative
of the second section both follow from the Ward identity.
-/

noncomputable section
namespace ECSolve
open WeierstrassCurve.Affine
variable {A R : Type*} [AddCommGroup A] [CommRing R]

def cubic (a r s x y : R) := y^2 + (r*x+a)*y - (x^3+s*x^2)

namespace Frame

def Mark (F : Frame A R) (d : A) (x y : R) : Prop :=
  F.W d = 1 ∧ F.W (d+F.e) = 1 ∧ F.X d = x ∧ F.Y d = F.a*y

variable {F : Frame A R} {d : A} {x y : R}

theorem Mark.minus (h : F.Mark d x y) : F.W (d-F.e) = -x := by
  rw [← h.2.2.1, X,h.2.1,one_mul,neg_neg]

theorem Mark.plus_two (h : F.Mark d x y) : F.W (d+F.e+F.e) * x^2 = F.a * y := by
  simpa only [Y,h.minus,neg_sq] using h.2.2.2

variable [IsDomain R]

theorem Mark.equation (h : F.Mark d x y) : cubic F.a F.r F.s x y = 0 := by
  have he := F.curve_homogeneous d
  rw [h.1,h.2.2.1,h.2.2.2] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 F.ha)
  unfold cubic
  linear_combination he

theorem Mark.minus_two (h : F.Mark d x y) : F.W (d-F.e-F.e) = F.a * (-y-F.r*x-F.a) := by
  have ht := F.trace d
  rw [h.1,h.2.2.1,h.2.2.2,Ybar,h.2.1] at ht
  linear_combination ht

theorem Mark.doubled (h : F.Mark d x y) : F.W (d+d) = 2*y + F.r*x + F.a := by
  have ht := F.difference d
  rw [h.1,h.2.2.2,Ybar,h.2.1,h.minus_two] at ht
  apply mul_left_cancel₀ F.ha
  linear_combination -ht

omit [IsDomain R] in
theorem choose_ordinate (F : Frame A R) (d : A) {x : R} (hd : F.W d = 1)
    (hp : F.W (d+F.e) = 1) (hx : F.X d = x) (ha : IsUnit F.a) :
    ∃ y, F.Mark d x y := by
  refine ⟨(ha.unit⁻¹).val * F.Y d,hd,hp,hx,?_⟩
  rw [← mul_assoc,show F.a * (ha.unit⁻¹).val = 1 from Units.mul_inv ha.unit,one_mul]

end Frame

theorem cubic_unique [IsDomain R] {a r s x y z : R}
    (hy : cubic a r s x y = 0) (hz : cubic a r s x z = 0)
    (hsep : y+z+r*x+a ≠ 0) : y = z := by
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ hsep
  unfold cubic at hy hz
  linear_combination hy - hz

end ECSolve
