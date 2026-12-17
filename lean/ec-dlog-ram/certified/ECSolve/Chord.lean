import ECSolve.Active

/-!
# Secants in terms of four values of a net

The shifted Ward identity computes the intercept of the chord up to the
difference of the two abscissae. Using the opposite chord as well avoids
computing the third ordinate. All divisions are restricted to affine inputs
with distinct, nonzero abscissae.
-/

noncomputable section
namespace ECSolve.Frame
open WeierstrassCurve.Affine

variable {A K : Type*} [AddCommGroup A] [Field K] (F : Frame A K)

def det (u v : A) := F.y u * F.x v - F.x u * F.y v

theorem x_neg (u : A) : F.x (-u) = F.x u := by
  rw [x, x, X, X, show -u+F.e = -(u-F.e) by abel, show -u-F.e = -(u+F.e) by abel,
    F.odd, F.odd, F.odd, neg_sq, neg_mul_neg, mul_comm]

theorem y_neg (u : A) (hu : F.W u ≠ 0) :
    F.y (-u) = F.curve.negY (F.x u) (F.y u) := by
  rw [F.neg_ordinate u hu, y, Y, Ybar, show -u+F.e+F.e = -(u-F.e-F.e) by abel,
    show -u-F.e = -(u+F.e) by abel, F.odd, F.odd, F.odd, neg_sq]
  ring

theorem det_neg (u v : A) (hu : F.W u ≠ 0) (hv : F.W v ≠ 0) :
    F.det (-u) (-v) = -F.det u v - F.a * (F.x v - F.x u) := by
  rw [det, F.x_neg, F.x_neg, F.y_neg _ hu, F.y_neg _ hv, negY, negY, det]
  simp only [curve]
  ring

theorem intercept (u v : A) (hu : F.W u ≠ 0) (hv : F.W v ≠ 0) :
    F.det u v * F.W u^3 * F.W v^3 =
       -(F.W (u+v+F.e) * F.W (u-v) * F.W (u-F.e) * F.W (v-F.e)) := by
  have h := F.law u v F.e F.e
  rw [F.two, F.one, show F.e+u+F.e = u+F.e+F.e by abel,
    show F.e-u = -(u-F.e) by abel, F.odd] at h
  have ha := F.ha
  unfold det y Y x X
  field_simp
  linear_combination F.W (u-F.e) * F.W (v-F.e) * h

theorem opposite (u v : A) (hu : F.W u ≠ 0) (hv : F.W v ≠ 0) :
    F.det (-u) (-v) * F.W u^3 * F.W v^3 =
       -(F.W (u+v-F.e) * F.W (u-v) * F.W (u+F.e) * F.W (v+F.e)) := by
  have h := F.intercept (-u) (-v) (by rw [F.odd]; exact neg_ne_zero.mpr hu)
    (by rw [F.odd]; exact neg_ne_zero.mpr hv)
  rw [show -u+-v+F.e = -(u+v-F.e) by abel, show -u- -v = -(u-v) by abel,
    show -u-F.e = -(u+F.e) by abel, show -v-F.e = -(v+F.e) by abel,
    F.odd, F.odd, F.odd, F.odd, F.odd, F.odd] at h
  linear_combination h

theorem third (u v : A) (hu : F.W u ≠ 0) (hv : F.W v ≠ 0) (hw : F.W (u+v) ≠ 0) :
    F.det u v * F.det (-u) (-v) =
    -(F.x (u+v) * F.x u * F.x v * (F.x v-F.x u)^2) := by
  apply mul_right_cancel₀ (show (F.W u^3 * F.W v^3)^2 ≠ 0 from
    pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)))
  rw [pow_two, mul_mul_mul_comm, ← mul_assoc (F.det u v), F.intercept u v hu hv,
    ← mul_assoc (F.det (-u) (-v)), F.opposite u v hu hv]
  have h : F.x v - F.x u = F.W (u+v) * F.W (u-v) / (F.W u^2 * F.W v^2) := by
    rw [F.polar_affine _ _ hu hv]
    field_simp
  rw [h, x, x, x, X, X, X]
  field_simp

variable [DecidableEq K]

theorem chord (u v : A) (hu : F.W u ≠ 0) (hv : F.W v ≠ 0) (hx : F.x u ≠ F.x v) :
    F.det u v * F.det (-u) (-v) = -(F.curve.addX (F.x u) (F.x v)
      (F.curve.slope (F.x u) (F.x v) (F.y u) (F.y v)) * F.x u * F.x v *
      (F.x v - F.x u)^2) := by
  have h₁ := F.equation u hu
  have h₂ := F.equation v hv
  rw [equation_iff] at h₁ h₂
  rw [F.det_neg _ _ hu hv, det, addX, slope_of_X_ne hx, ← neg_sub (F.x u) (F.x v),
    neg_sq]
  simp only [curve] at *
  have hne := sub_ne_zero.mpr hx
  field_simp
  linear_combination
    (F.x v - F.x u) * F.x u * h₂ - (F.x v - F.x u) * F.x v * h₁

theorem sum_x (u v : A) (hu : F.W u ≠ 0) (hv : F.W v ≠ 0)
    (xu : F.x u ≠ 0) (xv : F.x v ≠ 0) (hx : F.x u ≠ F.x v) :
    F.W (u+v) ≠ 0 ∧ F.x (u+v) =
      F.curve.addX (F.x u) (F.x v) (F.curve.slope (F.x u) (F.x v) (F.y u) (F.y v)) := by
  have hd := sub_ne_zero.mpr (Ne.symm hx)
  have h := F.polar_affine u v hu hv
  have hw := left_ne_zero_of_mul (ne_of_eq_of_ne h
    (mul_ne_zero (mul_ne_zero hd (pow_ne_zero 2 hu)) (pow_ne_zero 2 hv)))
  refine ⟨hw, ?_⟩
  exact mul_right_cancel₀ xu (mul_right_cancel₀ xv (mul_right_cancel₀ (pow_ne_zero 2 hd)
    (neg_injective ((F.third u v hu hv hw).symm.trans (F.chord u v hu hv hx)))))

theorem sum_pm (reg : F.Regular) (u v : A) (hu : F.W u ≠ 0) (hv : F.W v ≠ 0)
    (xu : F.x u ≠ 0) (xv : F.x v ≠ 0) (hx : F.x u ≠ F.x v) :
    F.point reg (u+v) = F.point reg u + F.point reg v ∨
    F.point reg (u+v) = -(F.point reg u + F.point reg v) := by
  obtain ⟨hw,he⟩ := F.sum_x u v hu hv xu xv hx
  rw [F.point_affine reg hu, F.point_affine reg hv, F.point_affine reg hw, Point.add_of_X_ne hx]
  exact Point.X_eq_iff.mp he

end ECSolve.Frame
