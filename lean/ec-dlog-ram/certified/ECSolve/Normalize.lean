import ECSolve.NormalizeShift
import ECSolve.RankTwo

/-!
# Tangent coordinates on the original point group

The tangent at P is well defined since 2P is nonzero. After making it
horizontal the new quadratic coefficient is nonzero since 3P is nonzero.
The target abscissa is nonzero precisely when Q differs from P and -P.
The search transcript on these coordinates certifies the original problem.
-/

namespace ECSolve.Normalize
open WeierstrassCurve WeierstrassCurve.Affine ECIdentity.Search

variable {K : Type*} [Field K] {W : Affine K}

def xCoord : W.Point → K
  | .zero => 0
  | .some x _ _ => x

def yCoord : W.Point → K
  | .zero => 0
  | .some _ y _ => y

def tangent (W : Affine K) (u v : K) : Shift K :=
  ⟨u,v,Shift.numerator W u v / Shift.denominator W u v⟩

def center (P : W.Point) := tangent W (xCoord P) (yCoord P)

theorem coordinates {P : W.Point} (h : P ≠ 0) :
    W.Nonsingular (xCoord P) (yCoord P) := by
  cases P with
  | zero => exact (h rfl).elim
  | some x y hc => exact hc

theorem point_coordinates {P : W.Point} (h : P ≠ 0) :
    Point.some _ _ (coordinates h) = P := by
  cases P with
  | zero => exact (h rfl).elim
  | some x y hc => rfl

theorem denominator_a₃ (P : W.Point) :
    ((center P).target W).a₃ = Shift.denominator W (xCoord P) (yCoord P) := by
  simp only [center,tangent,Shift.target,Shift.denominator,negY]
  ring

theorem center_x (P : W.Point) : (center P).X (xCoord P) = 0 :=
  sub_self _

theorem center_y (P : W.Point) : (center P).Y (xCoord P) (yCoord P) = 0 := by
  rw [Shift.Y,center_x,mul_zero,sub_zero]
  exact sub_self _

theorem center_nonsingular {P : W.Point} (h : P ≠ 0) :
    ((center P).target W).Nonsingular 0 0 := by
  have hs := ((center P).nonsingular (W := W) rfl _ _).mpr (coordinates h)
  rwa [center_x,center_y] at hs

theorem center_a₆ {P : W.Point} (h : P ≠ 0) : ((center P).target W).a₆ = 0 :=
  (nonsingular_zero.mp (center_nonsingular h)).1

variable [DecidableEq K] {P Q : W.Point}

theorem long_nonzero (h : Long P) : P ≠ 0 := by
  simpa only [one_smul] using h 1 (by decide) (by decide)

theorem center_a₃ (h : Long P) : ((center P).target W).a₃ ≠ 0 := by
  rw [denominator_a₃,Shift.denominator,sub_ne_zero]
  intro hy
  have hz := Point.add_self_of_Y_eq (h₁ := coordinates (long_nonzero h)) hy
  rw [point_coordinates (long_nonzero h),← two_nsmul] at hz
  exact h 2 (by decide) (by decide) hz

theorem center_a₄ (h : Long P) : ((center P).target W).a₄ = 0 := by
  have hd := center_a₃ h
  rw [denominator_a₃] at hd
  calc
    _ = Shift.numerator W (xCoord P) (yCoord P) -
        (center P).k * Shift.denominator W (xCoord P) (yCoord P) := by
      simp only [Shift.target,center,tangent,Shift.numerator,Shift.denominator,negY]
      ring
    _ = 0 := by
      rw [center,tangent,div_mul_cancel₀ _ hd,sub_self]

theorem quadratic_ne_zero {V : Affine K} (h : V.Nonsingular 0 0)
    (ha : V.a₃ ≠ 0) (hb : V.a₄ = 0) (h₃ : (3:ℕ) • Point.some 0 0 h ≠ 0) :
    V.a₂ ≠ 0 := by
  intro hs
  have hy : (0:K) ≠ V.negY 0 0 := by simpa [negY] using ha
  have hl : V.slope 0 0 0 0 = 0 := by
    rw [slope_of_Y_ne rfl hy]
    simp [hb]
  have he : Point.some 0 0 h + Point.some 0 0 h = -Point.some 0 0 h := by
    rw [Point.add_self_of_Y_ne hy,Point.neg_some]
    simp [addY,negAddY,addX,hl,hs]
  apply h₃
  rw [show (3:ℕ) = 2+1 by rfl,add_smul,two_smul,one_smul,he,neg_add_cancel]

theorem center_base (h : P ≠ 0) :
    (center P).equiv (W := W) rfl P = .some 0 0 (center_nonsingular h) := by
  have he := (center P).equiv_some (W := W) rfl (coordinates h)
  simpa only [point_coordinates h,center_x,center_y] using he

theorem center_a₂ (h : Long P) : ((center P).target W).a₂ ≠ 0 := by
  apply quadratic_ne_zero (center_nonsingular (long_nonzero h)) (center_a₃ h) (center_a₄ h)
  rw [← center_base (long_nonzero h),← map_nsmul,ne_eq,map_eq_zero_iff _ ((center P).equiv (W := W) rfl).injective]
  exact h 3 (by decide) (by decide)

/-- The geometric branch conditions. -/
structure Ready (P Q : W.Point) : Prop where
  long : Long P
  finite : Q ≠ 0
  distinct : Q ≠ P
  opposite : Q ≠ -P

namespace Ready

variable (h : Ready P Q)

include h in
theorem abscissa : (center P).X (xCoord Q) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro hx
  have he := (Point.X_eq_iff (h₁ := coordinates h.finite)
    (h₂ := coordinates (long_nonzero h.long))).mp hx
  rw [point_coordinates h.finite,point_coordinates (long_nonzero h.long)] at he
  exact he.elim h.distinct h.opposite

include h in
theorem onCurve :
    let T := center P
    let V := T.target W
    cubic V.a₃ V.a₁ V.a₂ (T.X (xCoord Q)) (T.Y (xCoord Q) (yCoord Q)) = 0 := by
  have he := ((center P).equation (W := W) rfl _ _).mpr (coordinates h.finite).1
  rw [equation_iff',center_a₄ h.long,center_a₆ (long_nonzero h.long)] at he
  dsimp only [cubic]
  linear_combination he

/-- Five field elements computed directly from the coefficients and two points. -/
def input : Chart.Input K where
  a := ((center P).target W).a₃
  r := ((center P).target W).a₁
  s := ((center P).target W).a₂
  x := (center P).X (xCoord Q)
  y := (center P).Y (xCoord Q) (yCoord Q)
  ha := center_a₃ h.long
  hs := center_a₂ h.long
  hx := h.abscissa
  onCurve := h.onCurve

theorem changed : h.input.curve = (center P).target W := by
  ext
  · rfl
  · rfl
  · rfl
  · exact (center_a₄ h.long).symm
  · exact (center_a₆ (long_nonzero h.long)).symm

theorem discriminant : h.input.curve.Δ = W.Δ := by
  rw [h.changed,Shift.discriminant]

theorem smooth (hd : W.Δ ≠ 0) : h.input.curve.Δ ≠ 0 := by
  rw [h.discriminant]
  exact hd

def equiv : W.Point ≃+ h.input.curve.Point := (center P).equiv h.changed

theorem base : h.equiv P = h.input.P := by
  have he := (center P).equiv_some h.changed (coordinates (long_nonzero h.long))
  simpa only [point_coordinates (long_nonzero h.long),center_x,center_y,equiv,Chart.Input.P] using he

theorem mark (hd : W.Δ ≠ 0) : h.equiv Q = h.input.Q (h.smooth hd) := by
  have he := (center P).equiv_some h.changed (coordinates h.finite)
  rw [point_coordinates h.finite] at he
  exact he

theorem base_long : Long h.input.P := by
  intro n hn ht
  rw [← h.base,← map_nsmul,ne_eq,map_eq_zero_iff _ h.equiv.injective]
  exact h.long n hn ht

theorem base_kill (m : ℕ) : m • h.input.P = 0 ↔ m • P = 0 := by
  rw [← h.base,← map_nsmul,map_eq_zero_iff _ h.equiv.injective]

theorem mark_kill (hd : W.Δ ≠ 0) (m : ℕ) :
    m • h.input.Q (h.smooth hd) = 0 ↔ m • Q = 0 := by
  rw [← h.mark hd,← map_nsmul,map_eq_zero_iff _ h.equiv.injective]

theorem hit (hd : W.Δ ≠ 0) (m : ℕ) :
    m • h.input.P = h.input.Q (h.smooth hd) ↔ m • P = Q := by
  rw [← h.base,← h.mark hd,← map_nsmul,h.equiv.injective.eq_iff]

theorem order : addOrderOf h.input.P = addOrderOf P := by
  rw [← h.base,h.equiv.addOrderOf_eq]

theorem absent (hd : W.Δ ≠ 0) :
    (¬ ∃ m : ℕ, m • h.input.P = h.input.Q (h.smooth hd)) ↔ ¬ ∃ m : ℕ, m • P = Q := by
  simp only [h.hit hd]

theorem valid (hd : W.Δ ≠ 0) (out : Option ℕ) :
    Valid h.input.P (h.input.Q (h.smooth hd)) out ↔ Valid P Q out := by
  cases out <;> simp only [Valid,h.hit hd,h.order]

theorem certified (hd : W.Δ ≠ 0) {m : ℕ} {t : Transcript}
    (ht : Certified h.input.P (h.input.Q (h.smooth hd)) m t) :
    Certified P Q m t where
  period := ht.period.trans h.order
  result := (h.valid hd _).mp ht.result
  growthLength := ht.growthLength
  refinementLength := ht.refinementLength
  targetLength := ht.targetLength
  absent := ht.absent
  growthBound := ht.growthBound
  refinementBound := ht.refinementBound
  targetBound := ht.targetBound
  queries := ht.queries
  overall := ht.overall

variable [Fintype K] {b d m : ℕ}

/-- With the odd annihilator supplied, the actual chart weights recover the
original order and least nonnegative logarithm or certify nonmembership. -/
theorem odd_search (hd : W.Δ ≠ 0) (hq : 9 ≤ Fintype.card K)
    (hb : Odd b) (hsize : m < b^d) (hm : Odd m) (hc : (m:K) ≠ 0)
    (hP : m • P = 0) (hQ : m • Q = 0) :
    let wt := h.input.weights hq b d m hsize
    (∃! t, Trace (wt 0) (wt Chart.Input.second) m t) ∧
      ∀ t, Trace (wt 0) (wt Chart.Input.second) m t → Certified P Q m t := by
  have hs := h.input.odd_search (h.smooth hd) h.base_long hq hb hsize hm hc
    ((h.base_kill m).mpr hP) ((h.mark_kill hd m).mpr hQ)
  exact ⟨hs.1,fun t ht => h.certified hd (hs.2 t ht)⟩

end Ready
end ECSolve.Normalize
