import ECSolve.Height
import ECSolve.Frame

/-!
# Clearing denominators without localizing the branch ring

A pair (d,df) is admissible when both components have small weighted degree
and d is nonzero at the destination. The ambient ring may have zero
divisors. In particular none of the identities below cancels a factor on
a nodal branch.
-/

noncomputable section
namespace ECSolve.Height
open Finset

variable {ι K R : Type*} [Field K] [CommRing R]

def Bdd (V : Vars ι K R) (σ : R →+* K) (d : ℕ) (x : R) :=
  ∃ t : R, σ t ≠ 0 ∧ Poly V d t ∧ Poly V d (t*x)

namespace Bdd

variable {V : Vars ι K R} {σ : R →+* K} {d e : ℕ} {f g : R}

theorem poly (h : Poly V d f) : Bdd V σ d f := by
  exact ⟨1,by rw [map_one];exact one_ne_zero,Poly.one,by rwa [one_mul]⟩

theorem one : Bdd V σ d 1 := poly Poly.one
theorem zero : Bdd V σ d 0 := poly Poly.zero

theorem mono (h : Bdd V σ d f) (he : d ≤ e) : Bdd V σ e f := by
  obtain ⟨a,ha,hx,hf⟩ := h
  exact ⟨a,ha,hx.mono he,hf.mono he⟩

theorem neg (h : Bdd V σ d f) : Bdd V σ d (-f) := by
  obtain ⟨a,ha,hx,hf⟩ := h
  exact ⟨a,ha,hx, by rw [mul_neg]; exact hf.neg⟩

theorem mul (h : Bdd V σ d f) (k : Bdd V σ e g) : Bdd V σ (d+e) (f*g) := by
  obtain ⟨a,ha,hx,hf⟩ := h
  obtain ⟨b,hb,hy,hg⟩ := k
  exact ⟨a*b, by rw [map_mul];exact mul_ne_zero ha hb, hx.mul hy,
    by rw [mul_mul_mul_comm];exact hf.mul hg⟩

theorem add (h : Bdd V σ d f) (k : Bdd V σ e g) : Bdd V σ (d+e) (f+g) := by
  obtain ⟨a,ha,hx,hf⟩ := h
  obtain ⟨b,hb,hy,hg⟩ := k
  refine ⟨a*b,by rw [map_mul];exact mul_ne_zero ha hb,hx.mul hy,?_⟩
  rw [show a*b*(f+g) = a*f*b+a*(b*g) by ring]
  exact (hf.mul hy).add (hx.mul hg)

theorem sub (h : Bdd V σ d f) (k : Bdd V σ e g) : Bdd V σ (d+e) (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem pow (h : Bdd V σ d f) (n : ℕ) : Bdd V σ (d*n) (f^n) := by
  obtain ⟨a,ha,hx,hf⟩ := h
  exact ⟨a^n,by rw [map_pow];exact pow_ne_zero n ha,hx.pow n,by rw [← mul_pow];exact hf.pow n⟩

/-- This is an implication about cleared equations. It is valid even if
the pivot g is zero on every other branch. -/
theorem by_pivot (p : Bdd V σ e g) (hp : σ g ≠ 0) (h : Bdd V σ d (f*g)) :
    Bdd V σ (d+e) f := by
  obtain ⟨a,ha,hx,hf⟩ := h
  obtain ⟨b,hb,hy,hg⟩ := p
  refine ⟨a*(b*g),by rw [map_mul,map_mul];exact mul_ne_zero ha (mul_ne_zero hb hp),hx.mul hg,?_⟩
  rw [show a*(b*g)*f = a*(f*g)*b by ring]
  exact hf.mul hy

/-- The finite product supplies both kinds of cleared factors needed by
the halving recursion. No extra choice of a nonzero pivot is made here. -/
private theorem atom_pair (h : Bdd V σ d f) :
    ∃ b : R, σ b ≠ 0 ∧ Poly V (2*d) b ∧ Poly V (2*d) (b*f) ∧
      (σ f ≠ 0 → ∃ m : R, f*m = b ∧ Poly V (2*d) m) := by
  obtain ⟨a,ha,hx,hf⟩ := h
  rw [two_mul]
  by_cases hn : σ f = 0
  · exact ⟨a,ha,hx.mono (Nat.le_add_right ..),hf.mono (Nat.le_add_right ..),
      fun he => (he hn).elim⟩
  refine ⟨a*(a*f),?_,hx.mul hf,?_,?_⟩
  · rw [map_mul,map_mul]
    exact mul_ne_zero ha (mul_ne_zero ha hn)
  · rw [show a*(a*f)*f=a*f*(a*f) by ring]
    exact hf.mul hf
  · exact fun _ => ⟨a*a,by ring,hx.mul hx⟩

theorem common {α : Type*} (s : Finset α) (w : α → R)
    (hw : ∀ i ∈ s, Bdd V σ d (w i)) :
    ∃ D : R, σ D ≠ 0 ∧ Poly V (2*d*s.card) D ∧
      (∀ i ∈ s, Poly V (2*d*s.card) (D*w i)) ∧
      (∀ i ∈ s, σ (w i) ≠ 0 → ∃ m : R, w i*m = D ∧ Poly V (2*d*s.card) m) := by
  classical
  have H : ∀ i, ∃ b : R, i ∈ s → σ b ≠ 0 ∧ Poly V (2*d) b ∧
      Poly V (2*d) (b*w i) ∧ (σ (w i) ≠ 0 → ∃ m, w i*m = b ∧ Poly V (2*d) m) := by
    intro i
    by_cases h : i ∈ s
    · obtain ⟨b,hb⟩ := atom_pair (hw i h)
      exact ⟨b,fun _ => hb⟩
    exact ⟨1,fun hi => (h hi).elim⟩
  choose b hb using H
  have H₀ (i : α) (hi : i ∈ s) : Poly V (2*d) (b i) := (hb i hi).2.1
  refine ⟨∏ i ∈ s,b i,?_,Poly.prod H₀,?_,?_⟩
  · rw [map_prod]
    exact prod_ne_zero_iff.mpr (fun i hi => (hb i hi).1)
  · intro i hi
    have hf := (hb i hi).2.2.1
    have hg := Poly.prod (s := s.erase i) (w := b) (d := 2*d)
      (fun j hj => H₀ j (mem_of_mem_erase hj))
    rw [← prod_erase_mul _ _ hi,mul_assoc _ (b i) (w i)]
    have ht := hg.mul hf
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,card_erase_add_one hi] at ht
    exact ht
  intro i hi hn
  obtain ⟨m,hm,hdeg⟩ := (hb i hi).2.2.2 hn
  refine ⟨(∏ j ∈ s.erase i, b j)*m,?_,?_⟩
  · rw [mul_left_comm,hm,prod_erase_mul _ _ hi]
  have hg := Poly.prod (s := s.erase i) (w := b) (d := 2*d)
    (fun j hj => H₀ j (mem_of_mem_erase hj))
  have ht := hg.mul hdeg
  rw [← Nat.mul_succ,Nat.succ_eq_add_one,card_erase_add_one hi] at ht
  exact ht

end Bdd
end ECSolve.Height
