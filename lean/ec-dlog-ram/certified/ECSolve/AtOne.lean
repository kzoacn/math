import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A partial specialization of series at one

Evaluation at one is defined only on rational series regular there. We
use the graph of that ring homomorphism, with explicit numerator and
denominator witnesses. The denominator need not be invertible at zero.
-/

noncomputable section
namespace ECSolve

open PowerSeries
variable {K : Type*} [Field K]

def AtOne (f : K⟦X⟧) (c : K) : Prop :=
  ∃ p q : Polynomial K, q.eval 1 ≠ 0 ∧
    f * (q : K⟦X⟧) = (p : K⟦X⟧) ∧ c * q.eval 1 = p.eval 1

namespace AtOne
variable {x y f g : K⟦X⟧} {a b c d : K}

theorem poly (p : Polynomial K) : AtOne (p : K⟦X⟧) (p.eval 1) :=
  ⟨p,1,by simp,by simp,by simp⟩

theorem fixed (a : K) : AtOne (C a) a := by
  simpa only [Polynomial.coe_C, Polynomial.eval_C] using poly (Polynomial.C a)

theorem zero : AtOne (0:K⟦X⟧) 0 := by simpa only [map_zero] using fixed (0:K)
theorem one : AtOne (1:K⟦X⟧) 1 := by simpa only [map_one] using fixed (1:K)
theorem param : AtOne (X:K⟦X⟧) 1 := by
  simpa only [Polynomial.coe_X,Polynomial.eval_X] using poly (Polynomial.X : Polynomial K)

theorem unique (ha : AtOne x a) (hb : AtOne x b) : a = b := by
  obtain ⟨p,q,hq,hx,he⟩ := ha
  obtain ⟨r,s,hs,hy,hf⟩ := hb
  have h : p*s = r*q := by
    apply Polynomial.coe_inj.mp
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hx, ← hy]
    ring
  have hh := congrArg (Polynomial.eval 1) h
  rw [Polynomial.eval_mul,Polynomial.eval_mul,← he,← hf] at hh
  apply mul_right_cancel₀ (mul_ne_zero hq hs)
  linear_combination hh

theorem add (ha : AtOne x a) (hb : AtOne y b) : AtOne (x+y) (a+b) := by
  obtain ⟨p,q,hq,hx,he⟩ := ha
  obtain ⟨r,s,hs,hy,hf⟩ := hb
  refine ⟨p*s+r*q,q*s,by rw [Polynomial.eval_mul]; exact mul_ne_zero hq hs,?_,?_⟩
  · rw [Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_mul,←hx,←hy]
    ring
  · rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,←he,←hf]
    ring

theorem mul (ha : AtOne x a) (hb : AtOne y b) : AtOne (x*y) (a*b) := by
  obtain ⟨p,q,hq,hx,he⟩ := ha
  obtain ⟨r,s,hs,hy,hf⟩ := hb
  refine ⟨p*r,q*s,by rw [Polynomial.eval_mul]; exact mul_ne_zero hq hs,?_,?_⟩
  · rw [Polynomial.coe_mul,Polynomial.coe_mul,← hx,← hy,mul_mul_mul_comm]
  · rw [Polynomial.eval_mul,Polynomial.eval_mul,←he,←hf,mul_mul_mul_comm]

theorem neg (ha : AtOne x a) : AtOne (-x) (-a) := by
  simpa using (fixed (-1:K)).mul ha

theorem sub (ha : AtOne x a) (hb : AtOne y b) : AtOne (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem pow (ha : AtOne x a) (n : ℕ) : AtOne (x^n) (a^n) := by
  induction n with
  | zero => simpa using (one (K := K))
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul ha

/-- Exact division after clearing, even if y is not a series unit. -/
theorem cancel (hy : AtOne y b) (hb : b ≠ 0) (hxy : AtOne (x*y) c)
    (he : a*b = c) : AtOne x a := by
  obtain ⟨p,q,hq,h₁,h₂⟩ := hy
  obtain ⟨r,s,hs,h₃,h₄⟩ := hxy
  refine ⟨r*q,s*p,?_,?_,?_⟩
  · rw [Polynomial.eval_mul,← h₂]
    exact mul_ne_zero hs (mul_ne_zero hb hq)
  · rw [Polynomial.coe_mul, Polynomial.coe_mul, ← h₁, ← h₃]
    ring
  · rw [Polynomial.eval_mul, Polynomial.eval_mul, ← h₂, ← h₄, ← he]
    ring

theorem of_eq_mul (hy : AtOne y b) (hb : b ≠ 0) (hg : AtOne g c) (hx : x*y = g)
    (he : a*b = c) : AtOne x a := cancel hy hb (hx.symm ▸ hg) he

theorem zero_iff (ha : AtOne x a) (hx : x = 0) : a = 0 :=
  ha.unique (hx.symm ▸ zero : AtOne x 0)

end AtOne

def Defined (f : K⟦X⟧) := ∃ a, AtOne f a

namespace Defined
variable {x y : K⟦X⟧} {a : K}

theorem of_at (h : AtOne x a) : Defined x := ⟨_,h⟩
theorem one : Defined (1:K⟦X⟧) := of_at AtOne.one
theorem zero : Defined (0:K⟦X⟧) := of_at AtOne.zero
theorem add (hx : Defined x) (hy : Defined y) : Defined (x+y) := by
  obtain ⟨_,h⟩ := hx
  obtain ⟨_,g⟩ := hy
  exact of_at (h.add g)

theorem mul (hx : Defined x) (hy : Defined y) : Defined (x*y) := by
  obtain ⟨_,h⟩ := hx
  obtain ⟨_,g⟩ := hy
  exact of_at (h.mul g)

theorem sub (hx : Defined x) (hy : Defined y) : Defined (x-y) := by
  obtain ⟨_,h⟩ := hx
  obtain ⟨_,g⟩ := hy
  exact of_at (h.sub g)

theorem neg (hx : Defined x) : Defined (-x) := by
  obtain ⟨_,h⟩ := hx
  exact of_at h.neg

theorem pow (hx : Defined x) (n : ℕ) : Defined (x^n) := by
  obtain ⟨_,h⟩ := hx
  exact of_at (h.pow n)

theorem cancel (hy : AtOne y a) (ha : a ≠ 0) (h : Defined (x*y)) : Defined x := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c/a, AtOne.cancel hy ha hc (div_mul_cancel₀ _ ha)⟩

end Defined

end ECSolve
