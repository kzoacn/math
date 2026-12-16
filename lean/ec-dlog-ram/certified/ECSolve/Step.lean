import ECSolve.Frame

/-!
# Translating one index by the distinguished step

The active part of a coset contains at least one nonzero entry. We prove that
adjacent zeros force the whole coset to vanish, and that one step on an active
coset agrees with addition in Mathlib's point group, including tangent and pole
cases. The generic construction can also use a singular special fibre if its
displayed points are nonsingular.
-/

noncomputable section

namespace ECSolve.Frame

open WeierstrassCurve.Affine

variable {A K : Type*} [AddCommGroup A] [Field K] (F : Frame A K)

def Active (v : A) : Prop := F.W v ≠ 0 ∨ F.W (v+F.e) ≠ 0

theorem next_zero (v : A) (h : F.W v = 0) (h' : F.W (v+F.e+F.e) = 0) :
    F.W (v+F.e) = 0 := by
  have t := F.trace (v+F.e)
  rw [Y, Ybar, X, add_sub_cancel_right, h, h'] at t
  by_contra hv
  exact (mul_ne_zero (pow_ne_zero 2 F.ha) (pow_ne_zero 3 hv)) (by linear_combination t)

theorem active_add (v : A) : F.Active (v+F.e) ↔ F.Active v := by
  unfold Active
  constructor
  · rintro (h|h)
    · exact Or.inr h
    by_cases hv : F.W (v+F.e) ≠ 0
    · exact Or.inr hv
    left
    intro ht
    have t := F.trace (v+F.e+F.e)
    rw [Y, Ybar, X, add_sub_cancel_right, add_sub_cancel_right,
      not_ne_iff.mp hv, ht] at t
    exact (mul_ne_zero (pow_ne_zero 2 F.ha) (pow_ne_zero 3 h)) (by linear_combination t)
  · rintro (h|h)
    · by_cases hv : F.W (v+F.e) ≠ 0
      · exact Or.inl hv
      right
      intro ht
      have t := F.trace v
      rw [Y, Ybar, X, ht, not_ne_iff.mp hv] at t
      exact (mul_ne_zero (pow_ne_zero 2 F.ha) (pow_ne_zero 3 h)) (by linear_combination t)
    exact Or.inl h

theorem neg_ordinate (v : A) (hv : F.W v ≠ 0) :
    F.curve.negY (F.x v) (F.y v) = F.Ybar v / (F.a * F.W v^3) := by
  simp only [curve, negY, x, y]
  have ha := F.ha
  field_simp
  linear_combination -F.trace v

theorem after_zero (v : A) (hv : F.W v = 0) :
    F.x (v+F.e) = 0 ∧ F.y (v+F.e) = 0 := by
  simp [x, X, y, Y, hv]

theorem before_zero (v : A) (hv : F.W v ≠ 0) (hw : F.W (v+F.e) = 0) :
    F.x v = 0 ∧ F.y v = -F.a := by
  have t := F.neg_ordinate v hv
  have hx : F.x v = 0 := by simp [x, X, hw]
  simp only [negY, hx, curve, mul_zero, sub_zero, Ybar, hw, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_div] at t
  exact ⟨hx, by linear_combination -t⟩

def grad (v : A) :=
  -(F.W (v+F.e+F.e) * F.W (v-F.e)) / (F.a * F.W v * F.W (v+F.e))

theorem through (v : A) (hv : F.W v ≠ 0) (hw : F.W (v+F.e) ≠ 0) :
    F.y v = F.grad v * F.x v := by
  have ha := F.ha
  unfold grad x X y Y
  field_simp

theorem next_x (v : A) (hv : F.W v ≠ 0) (hw : F.W (v+F.e) ≠ 0) :
    F.x (v+F.e) = F.curve.addX (F.x v) 0 (F.grad v) := by
  have ha := F.ha
  simp only [curve, addX, sub_zero]
  by_cases hx : F.x v = 0
  · have hm : F.W (v-F.e) = 0 := by
      simpa [x, X, hv, hw] using hx
    have he := F.somos (v+F.e)
    rw [add_sub_cancel_right, hm] at he
    have hg : F.grad v = 0 := by simp [grad, hm]
    rw [hg, hx, x, X, add_sub_cancel_right]
    field_simp
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linear_combination he
  · apply mul_left_cancel₀ hx
    have hp : F.x v * F.x (v+F.e) = -F.a * F.grad v := by
      rw [x, x, X, X, grad, add_sub_cancel_right]
      field_simp
    rw [hp]
    have h := F.equation v hv
    rw [equation_iff, F.through v hv hw] at h
    simp only [curve, zero_mul, add_zero] at h
    apply mul_left_cancel₀ hx
    linear_combination -h

theorem next_y (v : A) (hv : F.W v ≠ 0) (hw : F.W (v+F.e) ≠ 0) :
    F.y (v+F.e) = F.curve.addY (F.x v) 0 (F.y v) (F.grad v) := by
  have ha := F.ha
  rw [addY, negAddY, ← F.next_x v hv hw, F.through v hv hw,
    show F.grad v * (F.x (v+F.e) - F.x v) + F.grad v * F.x v =
        F.grad v * F.x (v+F.e) by ring]
  have h : F.curve.negY (F.x (v+F.e)) (F.y (v+F.e)) = F.grad v * F.x (v+F.e) := by
    rw [F.neg_ordinate _ hw, grad, x, X, Ybar, add_sub_cancel_right]
    field_simp
  rw [← h, negY_negY]

def Regular : Prop := ∀ v, F.W v ≠ 0 → F.curve.Nonsingular (F.x v) (F.y v)

theorem regular_of_smooth (hd : F.curve.Δ ≠ 0) : F.Regular :=
  fun v hv => (equation_iff_nonsingular_of_Δ_ne_zero hd).mp (F.equation v hv)

theorem regular_of_double (h : ∀ v, F.W v ≠ 0 → F.W (v+v) ≠ 0) : F.Regular := by
  intro v hv
  refine ⟨F.equation v hv, Or.inr ?_⟩
  rw [evalEval_polynomialY]
  change 2 * F.y v + F.r * F.x v + F.a ≠ 0
  exact left_ne_zero_of_mul (F.twice v hv ▸ h v hv)

variable [DecidableEq K]

def base : F.curve.Point :=
  Point.some 0 0 (nonsingular_zero.mpr ⟨rfl, Or.inl F.ha⟩)

def point (reg : F.Regular) (v : A) : F.curve.Point :=
  if h : F.W v = 0 then 0 else Point.some _ _ (reg v h)

theorem point_affine (reg : F.Regular) {v : A} (hv : F.W v ≠ 0) :
    F.point reg v = Point.some _ _ (reg v hv) := dif_neg hv

theorem point_zero (reg : F.Regular) {v : A} (hv : F.W v = 0) :
    F.point reg v = 0 := dif_pos hv

theorem point_eq_zero (reg : F.Regular) (v : A) :
    F.point reg v = 0 ↔ F.W v = 0 := by
  by_cases h : F.W v = 0
  · exact iff_of_true (F.point_zero reg h) h
  rw [F.point_affine reg h]
  exact iff_of_false (Point.some_ne_zero _) h

omit [DecidableEq K] in
theorem base_ne_zero : F.base ≠ 0 := Point.some_ne_zero _

omit [DecidableEq K] in
theorem base_ne_neg : F.base ≠ -F.base := by
  intro h
  rw [base, Point.neg_some, Point.some.injEq] at h
  simpa [negY, curve, F.ha] using h.2

theorem base_add_ne : F.base + F.base ≠ 0 := by
  intro h
  exact F.base_ne_neg (eq_neg_of_add_eq_zero_left h)

theorem step (reg : F.Regular) (v : A) (h : F.Active v) :
    F.point reg (v+F.e) = F.point reg v + F.base := by
  by_cases hv : F.W v = 0
  · have hw := h.resolve_left (not_not.mpr hv)
    rw [F.point_zero reg hv, zero_add, F.point_affine reg hw, base, Point.some.injEq]
    exact F.after_zero v hv
  by_cases hw : F.W (v+F.e) = 0
  · rw [F.point_zero reg hw, eq_comm, add_eq_zero_iff_eq_neg,
      F.point_affine reg hv, base, Point.neg_some, Point.some.injEq]
    simpa [curve, negY] using F.before_zero v hv hw
  have ht := F.through v hv hw
  have hne : ¬(F.x v = 0 ∧ F.y v = F.curve.negY 0 0) := by
    rintro ⟨hx,hy⟩
    rw [ht, hx] at hy
    simp [curve, negY, F.ha] at hy
  have hg : F.curve.slope (F.x v) 0 (F.y v) 0 = F.grad v := by
    by_cases hx : F.x v = 0
    · have hm : F.W (v-F.e) = 0 := by simpa [x, X, hv, hw] using hx
      rw [slope_of_Y_ne hx (fun hy => hne ⟨hx,hy⟩), ht, hx]
      simp [curve, grad, hm]
    rw [slope_of_X_ne hx, ht, sub_zero, sub_zero, mul_div_cancel_right₀ _ hx]
  rw [F.point_affine reg hv, F.point_affine reg hw, base, Point.add_some hne, Point.some.injEq, hg]
  exact ⟨F.next_x v hv hw, F.next_y v hv hw⟩

end ECSolve.Frame
