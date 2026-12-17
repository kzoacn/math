import ECSolve.TraceReadCellCost

/-!
# Fractions without inversion

A strong representative of `v` has nonzero denominator and numerator equal
to `v` times the denominator. In a weak representative only the second
condition is required. When a secant degenerates at equal points,
`0 / 0` is a weak representative of the true tangent slope. This convention
is used solely to prove completeness of a test by cross multiplication.
-/

namespace ECSolve.TraceRead

structure Ratio {K : Type*} [Field K] (S : Surface K) where
  num : Cell S
  den : Cell S

variable {K : Type*} [Field K] {S : Surface K} {L : Type*} [Field L] [Algebra K L]

namespace Ratio

open Cell

def ofCell (a : Cell S) : Ratio S := ⟨a,1⟩

def co (a : K) : Ratio S := ofCell (const a)

def load (r : Ratio S) : Ratio S := ⟨r.num.load, r.den.load⟩

def cost (r : Ratio S) := r.num.cost + r.den.cost

structure Shows (P : Sample S L) (strict : Bool) (r : Ratio S) (x : L) : Prop where
  eq : ev P r.num = x * ev P r.den
  valid : strict = true → ev P r.den ≠ 0

variable {P : Sample S L} {b : Bool} {r t : Ratio S} {x y : L}

theorem shows_ofCell (P : Sample S L) (b : Bool) (a : Cell S) :
    Shows P b (ofCell a) (ev P a) :=
  ⟨by simp [ofCell], fun _ => by simp [ofCell]⟩

theorem shows_co (P : Sample S L) (b : Bool) (a : K) :
    Shows P b (co a) (algebraMap K L a) := by
  rw [← ev_const P]
  exact shows_ofCell P b _

theorem Shows.nz (h : Shows P true r x) : ev P r.den ≠ 0 := h.valid rfl

theorem Shows.weaken (h : Shows P true r x) (b : Bool) : Shows P b r x :=
  ⟨h.eq,fun _ => h.nz⟩

theorem Shows.load (h : Shows P b r x) : Shows P b r.load x := ⟨h.eq,h.valid⟩

variable [DecidableEq K]

instance : Add (Ratio S) :=
  ⟨fun p q => ⟨p.num * q.den + q.num * p.den, p.den * q.den⟩⟩

instance : Sub (Ratio S) :=
  ⟨fun p q => ⟨p.num * q.den - q.num * p.den, p.den * q.den⟩⟩

instance : Mul (Ratio S) :=
  ⟨fun p q => ⟨p.num * q.num, p.den * q.den⟩⟩

instance : Div (Ratio S) :=
  ⟨fun p q => ⟨p.num * q.den, p.den * q.num⟩⟩

def cross (r t : Ratio S) : Cell S := r.num * t.den - t.num * r.den

def same (r t : Ratio S) : Run Bool := (cross r t).test

theorem Shows.add (hr : Shows P b r x) (ht : Shows P b t y) : Shows P b (r+t) (x+y) := by
  constructor
  · change ev P (r.num * t.den + t.num * r.den) = _ * ev P (r.den * t.den)
    rw [ev_add, ev_mul, ev_mul, ev_mul, hr.eq, ht.eq]
    ring
  intro hb
  change ev P (r.den * t.den) ≠ 0
  rw [ev_mul]
  exact mul_ne_zero (hr.valid hb) (ht.valid hb)

theorem Shows.sub (hr : Shows P b r x) (ht : Shows P b t y) : Shows P b (r-t) (x-y) := by
  constructor
  · change ev P (r.num * t.den - t.num * r.den) = _ * ev P (r.den * t.den)
    rw [ev_sub, ev_mul, ev_mul, ev_mul, hr.eq, ht.eq]
    ring
  intro hb
  change ev P (r.den * t.den) ≠ 0
  rw [ev_mul]
  exact mul_ne_zero (hr.valid hb) (ht.valid hb)

theorem Shows.mul (hr : Shows P b r x) (ht : Shows P b t y) : Shows P b (r*t) (x*y) := by
  constructor
  · change ev P (r.num * t.num) = _ * ev P (r.den * t.den)
    rw [ev_mul, ev_mul, hr.eq, ht.eq]
    ring
  intro hb
  change ev P (r.den * t.den) ≠ 0
  rw [ev_mul]
  exact mul_ne_zero (hr.valid hb) (ht.valid hb)

theorem Shows.quot (hr : Shows P b r x) (ht : Shows P b t y) {v : L}
    (he : x = v * y) (hy : b = true → y ≠ 0) : Shows P b (r/t) v := by
  constructor
  · change ev P (r.num * t.den) = _ * ev P (r.den * t.num)
    rw [ev_mul, ev_mul, hr.eq, ht.eq, he]
    ring
  intro hb
  change ev P (r.den * t.num) ≠ 0
  rw [ev_mul, ht.eq]
  exact mul_ne_zero (hr.valid hb) (mul_ne_zero (hy hb) (ht.valid hb))

theorem Shows.div (hr : Shows P b r x) (ht : Shows P b t y) (hy : y ≠ 0) :
    Shows P b (r/t) (x/y) := hr.quot ht (div_mul_cancel₀ _ hy).symm (fun _ => hy)

theorem Shows.cross_eq (hr : Shows P b r x) (ht : Shows P b t y) :
    ev P (cross r t) = (x-y) * (ev P r.den * ev P t.den) := by
  rw [←ev_mul]
  exact (hr.sub ht).eq

theorem Shows.cross_zero (hr : Shows P b r x) (ht : Shows P b t x) :
    ev P (cross r t) = 0 := by rw [hr.cross_eq ht, sub_self, zero_mul]

theorem Shows.cross_iff (hr : Shows P true r x) (ht : Shows P true t y) :
    ev P (cross r t) = 0 ↔ x = y := by
  rw [hr.cross_eq ht, mul_eq_zero]
  simp only [mul_ne_zero hr.nz ht.nz, or_false, sub_eq_zero]

theorem same_iff (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L] [DecidableEq L]
    (hΔ : S.W.Δ ≠ 0) (h₂ : ∀ P : Sample S L, P.pt + P.pt ≠ 0) (r t : Ratio S) :
    (same r t).val = true ↔ ∀ P : Sample S L, ev P (cross r t) = 0 :=
  test_iff L hΔ h₂ _

theorem cost_add (r t : Ratio S) : (r+t).cost ≤
    2*r.cost + 2*t.cost + 4*S.fee := by
  have h₁ := Cell.cost_mul r.num t.den
  have h₂ := Cell.cost_mul t.num r.den
  have h₃ := Cell.cost_add (r.num * t.den) (t.num * r.den)
  have h₄ := Cell.cost_mul r.den t.den
  change (r.num * t.den + t.num * r.den).cost + (r.den * t.den).cost ≤ _
  unfold cost
  omega

theorem cost_sub (r t : Ratio S) : (r-t).cost ≤
    2*r.cost + 2*t.cost + 4*S.fee := by
  have h₁ := Cell.cost_mul r.num t.den
  have h₂ := Cell.cost_mul t.num r.den
  have h₃ := Cell.cost_sub (r.num * t.den) (t.num * r.den)
  have h₄ := Cell.cost_mul r.den t.den
  change (r.num * t.den - t.num * r.den).cost + (r.den * t.den).cost ≤ _
  unfold cost
  omega

theorem cost_mul (r t : Ratio S) : (r*t).cost ≤ r.cost + t.cost + 2*S.fee := by
  have h₁ := Cell.cost_mul r.num t.num
  have h₂ := Cell.cost_mul r.den t.den
  change (r.num * t.num).cost + (r.den * t.den).cost ≤ _
  unfold cost
  omega

theorem cost_div (r t : Ratio S) : (r/t).cost ≤ r.cost + t.cost + 2*S.fee := by
  have h₁ := Cell.cost_mul r.num t.den
  have h₂ := Cell.cost_mul r.den t.num
  change (r.num * t.den).cost + (r.den * t.num).cost ≤ _
  unfold cost
  omega

theorem cost_same (r t : Ratio S) : (same r t).cost ≤ r.cost + t.cost + 4*S.fee := by
  have h₁ := Cell.cost_mul r.num t.den
  have h₂ := Cell.cost_mul t.num r.den
  have h₃ := Cell.cost_sub (r.num * t.den) (t.num * r.den)
  have h₄ := Cell.cost_test (r.num * t.den - t.num * r.den)
  unfold same cross cost
  omega

end Ratio
end ECSolve.TraceRead
