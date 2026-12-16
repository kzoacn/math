import ECSolve.Degree

/-!
# Keeping one denominator in sums of products

The exponent on each summand can be increased to the same budget before
summing. Empty products and empty sums need no special hypotheses.
-/

namespace ECSolve.Degree

open Finset ECSolve.Height

variable {ι K R α : Type*} [CommRing K] [CommRing R]

/-- A cleared expression with degree at most L per copy of the denominator. -/
def Cleared (V : Vars ι K R) (D : R) (L n : ℕ) (x : R) : Prop :=
  Poly V (L*n) (D^n * x)

namespace Cleared

variable {V : Vars ι K R} {D x y : R} {L m n : ℕ}

theorem single (h : Poly V L (D*x)) : Cleared V D L 1 x := by
  simpa only [Cleared, mul_one, pow_one] using h

theorem constant (h : Poly V 0 x) : Cleared V D L 0 x := by
  simpa only [Cleared, mul_zero, pow_zero, one_mul] using h

theorem mono (h : Cleared V D L m x) (hD : Poly V L D) (hm : m ≤ n) :
    Cleared V D L n x := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold Cleared at *
  rw [mul_add, pow_add, mul_right_comm]
  exact h.mul (hD.pow t)

theorem mul (hx : Cleared V D L m x) (hy : Cleared V D L n y) :
    Cleared V D L (m+n) (x*y) := by
  unfold Cleared at *
  rw [mul_add, pow_add, mul_mul_mul_comm]
  exact hx.mul hy

theorem mul_const (hx : Cleared V D L m x) (hy : Poly V 0 y) :
    Cleared V D L m (x*y) := by
  simpa only [add_zero] using hx.mul (constant hy)

theorem pow (hx : Cleared V D L m x) (k : ℕ) : Cleared V D L (m*k) (x^k) := by
  unfold Cleared at *
  rw [← mul_assoc, pow_mul, ← mul_pow]
  exact hx.pow k

theorem prod {s : Finset α} {f : α → R} {e : α → ℕ}
    (h : ∀ i ∈ s, Cleared V D L (e i) (f i)) :
    Cleared V D L (∑ i ∈ s, e i) (∏ i ∈ s, f i) := by
  unfold Cleared at *
  rw [mul_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_poly h

theorem prod_fin {t : ℕ} {f : Fin t → R} (h : ∀ i, Cleared V D L n (f i)) :
    Cleared V D L (t*n) (∏ i, f i) := by
  have he := prod (s := univ) (f := f) (e := fun _ => n) (fun i _ => h i)
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using he

theorem sum {s : Finset α} {f : α → R} (h : ∀ i ∈ s, Cleared V D L n (f i)) :
    Cleared V D L n (∑ i ∈ s, f i) := by
  unfold Cleared at *
  rw [mul_sum]
  exact Poly.sum h

end Cleared
end ECSolve.Degree
