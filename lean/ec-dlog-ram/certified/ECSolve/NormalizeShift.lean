import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Translation and shear on a long Weierstrass equation

The affine substitution sends (x,y) to (x-u,y-v-k(x-u)).  The unit in
the Weierstrass variable change is one.  The map and its inverse are
explicit on points, including the point at infinity.  The proof of
additivity includes vertical lines and tangents in every characteristic.
-/

namespace ECSolve.Normalize
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K]

structure Shift (K : Type*) where
  u : K
  v : K
  k : K

namespace Shift

variable (T : Shift K) {W V : Affine K}

def X (x : K) := x - T.u

def Y (x y : K) := y - T.v - T.k * T.X x

def change : VariableChange K := ⟨1, T.u, T.k, T.v⟩

def target (W : Affine K) : Affine K :=
  ⟨W.a₁ + 2*T.k, W.a₂ - T.k*W.a₁ + 3*T.u - T.k^2, W.a₃ + T.u*W.a₁ + 2*T.v,
    W.a₄ - T.k*W.a₃ + 2*T.u*W.a₂ - (T.v + T.u*T.k)*W.a₁ + 3*T.u^2 - 2*T.k*T.v,
    W.a₆ + T.u*W.a₄ + T.u^2*W.a₂ + T.u^3 - T.v*W.a₃ - T.v^2 - T.u*T.v*W.a₁⟩

theorem target_change (W : Affine K) : T.target W = T.change • W := by
  simp only [target,change,variableChange_def,inv_one,Units.val_one,one_pow,one_mul]

theorem discriminant (W : Affine K) : (T.target W).Δ = W.Δ := by
  rw [T.target_change,variableChange_Δ]
  simp only [change,inv_one,Units.val_one,one_pow,one_mul]

variable (e : V = T.target W)

include e in
theorem equation (x y : K) : V.Equation (T.X x) (T.Y x y) ↔ W.Equation x y := by
  subst V
  rw [equation_iff',equation_iff']
  simp only [target,Y,X]
  exact iff_of_eq (congrArg (· = (0 : K)) (by ring))

include e in
theorem negY_eq (x y : K) : V.negY (T.X x) (T.Y x y) = T.Y x (W.negY x y) := by
  subst V
  simp only [target,Y,X,negY]
  ring

theorem Y_inj (x y z : K) : T.Y x y = T.Y x z ↔ y = z := by
  simp only [Y,sub_left_inj]

include e in
theorem vertical (x₁ x₂ y₁ y₂ : K) :
    (T.X x₁ = T.X x₂ ∧ T.Y x₁ y₁ = V.negY (T.X x₂) (T.Y x₂ y₂)) ↔
    (x₁ = x₂ ∧ y₁ = W.negY x₂ y₂) := by
  rw [T.negY_eq e,show (T.X x₁ = T.X x₂) ↔ x₁ = x₂ by simp [X]]
  apply and_congr_right
  intro hx
  rw [hx,T.Y_inj]

def numerator (W : Affine K) (x y : K) := 3*x^2 + 2*W.a₂*x + W.a₄ - W.a₁*y

def denominator (W : Affine K) (x y : K) := y - W.negY x y

include e in
theorem numerator_eq (x y : K) :
    numerator V (T.X x) (T.Y x y) = numerator W x y - T.k * denominator W x y := by
  subst V
  simp only [target,Y,X,numerator,denominator,negY]
  ring

include e in
theorem denominator_eq (x y : K) :
    denominator V (T.X x) (T.Y x y) = denominator W x y := by
  rw [denominator,denominator,T.negY_eq e]
  unfold Y
  ring

theorem nonsingular_iff_num (W : Affine K) (x y : K) :
    W.Nonsingular x y ↔ W.Equation x y ∧ (numerator W x y ≠ 0 ∨ denominator W x y ≠ 0) := by
  rw [nonsingular_iff,numerator,denominator,sub_ne_zero,sub_ne_zero,negY,ne_comm]

include e in
theorem nonsingular (x y : K) :
    V.Nonsingular (T.X x) (T.Y x y) ↔ W.Nonsingular x y := by
  rw [nonsingular_iff_num,nonsingular_iff_num,T.equation e,T.numerator_eq e,T.denominator_eq e]
  by_cases h : denominator W x y = 0
  · rw [h,mul_zero,sub_zero]
  simp only [h,ne_eq,not_false_eq_true,or_true]

include e in
theorem backwards (x y : K) :
    W.Nonsingular (x+T.u) (y+T.k*x+T.v) ↔ V.Nonsingular x y := by
  rw [← T.nonsingular e]
  simp only [Y,X,add_sub_cancel_right]

def forward : W.Point → V.Point
  | .zero => .zero
  | .some x y h => .some (T.X x) (T.Y x y) ((T.nonsingular e x y).mpr h)

def back : V.Point → W.Point
  | .zero => .zero
  | .some x y h => .some (x+T.u) (y+T.k*x+T.v) ((T.backwards e x y).mpr h)

include e in
theorem left_inv (P : W.Point) : T.back e (T.forward e P) = P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [forward,back,Y,X,sub_add_cancel]

include e in
theorem right_inv (P : V.Point) : T.forward e (T.back e P) = P := by
  cases P with
  | zero => rfl
  | some x y h =>
    simp only [forward,back,Y,X,add_sub_cancel_right]

include e in
theorem addX_eq (x₁ x₂ l : K) :
    V.addX (T.X x₁) (T.X x₂) (l-T.k) = T.X (W.addX x₁ x₂ l) := by
  subst V
  simp only [addX,target,X]
  ring

include e in
theorem addY_eq (x₁ x₂ y₁ l : K) :
    V.addY (T.X x₁) (T.X x₂) (T.Y x₁ y₁) (l-T.k) =
    T.Y (W.addX x₁ x₂ l) (W.addY x₁ x₂ y₁ l) := by
  rw [addY,addY,negAddY,negAddY,T.addX_eq e,← T.negY_eq e]
  congr 1
  unfold Y X
  ring

variable [DecidableEq K]

include e in
theorem slope_eq {x₁ x₂ y₁ y₂ : K} (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (h : ¬ (x₁ = x₂ ∧ y₁ = W.negY x₂ y₂)) :
    V.slope (T.X x₁) (T.X x₂) (T.Y x₁ y₁) (T.Y x₂ y₂) = W.slope x₁ x₂ y₁ y₂ - T.k := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.negY x₂ y₂ := fun he => h ⟨hx,he⟩
    have hz := Y_eq_of_Y_ne h₁ h₂ hx hy
    subst x₂ y₂
    have hv : T.Y x₁ y₁ ≠ V.negY (T.X x₁) (T.Y x₁ y₁) :=
      fun he => h ((T.vertical e ..).mp ⟨rfl,he⟩)
    rw [slope_of_Y_ne rfl hv,slope_of_Y_ne rfl hy]
    change numerator V (T.X x₁) (T.Y x₁ y₁) / denominator V (T.X x₁) (T.Y x₁ y₁) =
      numerator W x₁ y₁ / denominator W x₁ y₁ - T.k
    have hd : denominator W x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    rw [T.numerator_eq e,T.denominator_eq e,sub_div,mul_div_cancel_right₀ _ hd]
  have hv : T.X x₁ ≠ T.X x₂ := by simpa only [X,ne_eq,sub_left_inj] using hx
  have hd := sub_ne_zero.mpr hx
  rw [slope_of_X_ne hv,slope_of_X_ne hx,
    show T.X x₁ - T.X x₂ = x₁ - x₂ by unfold X; ring,
    show T.Y x₁ y₁ - T.Y x₂ y₂ = y₁ - y₂ - T.k * (x₁ - x₂) by unfold Y X; ring,
    sub_div,mul_div_cancel_right₀ _ hd]

include e in
theorem forward_add (P Q : W.Point) :
    T.forward e (P+Q) = T.forward e P + T.forward e Q := by
  rcases P with _ | ⟨x₁,y₁,h₁⟩
  · simp only [← Point.zero_def,zero_add,show T.forward e 0 = 0 by rfl]
  rcases Q with _ | ⟨x₂,y₂,h₂⟩
  · simp only [← Point.zero_def,add_zero,show T.forward e 0 = 0 by rfl]
  by_cases h : x₁ = x₂ ∧ y₁ = W.negY x₂ y₂
  · have hv := (T.vertical e ..).mpr h
    rw [Point.add_of_Y_eq h.1 h.2,forward,forward,Point.add_of_Y_eq hv.1 hv.2]
    rfl
  have hv := mt (T.vertical e x₁ x₂ y₁ y₂).mp h
  simp only [Point.add_some h,forward,Point.add_some hv,
    T.slope_eq e h₁.1 h₂.1 h,T.addX_eq e,T.addY_eq e]

/-- The coordinate transformation, including its inverse on all points. -/
def equiv : W.Point ≃+ V.Point where
  toFun := T.forward e
  invFun := T.back e
  left_inv := T.left_inv e
  right_inv := T.right_inv e
  map_add' := T.forward_add e

theorem equiv_some {x y : K} (h : W.Nonsingular x y) :
    T.equiv e (.some x y h) = .some _ _ ((T.nonsingular e x y).mpr h) := rfl

end Shift
end ECSolve.Normalize
