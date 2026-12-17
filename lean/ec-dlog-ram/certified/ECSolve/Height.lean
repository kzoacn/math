import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

/-!
# Weighted polynomial expressions on a family of marked points

We keep the destination value and all the nodal branches in a single
commutative ring. The parameter has weight one and the ordinate generators
have weight two. A zero coefficient may be assigned any larger budget.
-/

namespace ECSolve.Height
open Finset

variable {ι K R : Type*} [CommRing K] [CommRing R]

structure Vars (ι K R : Type*) [CommRing K] [CommRing R] where
  C : K →+* R
  t : R
  y : ι → R

inductive Poly (V : Vars ι K R) : ℕ → R → Prop where
  | const (x : K) : Poly V 0 (V.C x)
  | param : Poly V 1 V.t
  | ord (i : ι) : Poly V 2 (V.y i)
  | add {d f g} : Poly V d f → Poly V d g → Poly V d (f+g)
  | neg {d f} : Poly V d f → Poly V d (-f)
  | mul {d e f g} : Poly V d f → Poly V e g → Poly V (d+e) (f*g)
  | mono {d e f} : Poly V d f → d ≤ e → Poly V e f

namespace Poly

variable {V : Vars ι K R} {d e : ℕ} {f g : R}

theorem zero : Poly V d 0 := by
  have h := (const (V := V) (0:K)).mono (Nat.zero_le d)
  rwa [map_zero] at h

theorem one : Poly V d 1 := by
  have h := (const (V := V) (1:K)).mono (Nat.zero_le d)
  rwa [map_one] at h

theorem sub (hf : Poly V d f) (hg : Poly V d g) : Poly V d (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (h : Poly V d f) (m : ℕ) : Poly V (d*m) (f^m) := by
  induction m with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

theorem mul_const (hf : Poly V d f) (hg : Poly V 0 g) : Poly V d (f*g) := by
  simpa using hf.mul hg

theorem sum {α : Type*} {s : Finset α} {w : α → R} (h : ∀ i ∈ s, Poly V d (w i)) :
    Poly V d (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem prod {α : Type*} {s : Finset α} {w : α → R} (h : ∀ i ∈ s, Poly V d (w i)) :
    Poly V (d*s.card) (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty];exact one
  | insert a s ha ih =>
    rw [prod_insert ha,card_insert_of_notMem ha,Nat.mul_succ,Nat.add_comm]
    exact (h a (mem_insert_self ..)).mul (ih (fun i hi => h i (mem_insert_of_mem hi)))

end Poly
end ECSolve.Height
