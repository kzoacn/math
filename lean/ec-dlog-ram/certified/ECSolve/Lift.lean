import ECIdentity.TateChange

/-!
# Lifting a finite family of formal equations

We specify the equations by their action on successive coefficients. The
right inverse is used once per order. No derivative or inverse at the
destination fibre is required.
-/

noncomputable section
namespace ECSolve.Lift
open PowerSeries ECIdentity.TateChange

variable {I R : Type*} [CommRing R]

def row (p : I → R⟦X⟧) (n : ℕ) : I → R := fun i => coeff n (p i)

def Start (b : I → R) (p : I → R⟦X⟧) := ∀ i, constantCoeff (p i) = b i

structure System (I R : Type*) [CommRing R] where
  base : I → R
  eval : (I → R⟦X⟧) → I → R⟦X⟧
  jac : (I → R) → I → R
  onto : Function.Surjective jac
  start : ∀ p, Start base p → Start 0 (eval p)
  jet : ∀ (n : ℕ), 0 < n → ∀ p q d,
    (∀ i, Jet n (p i) (q i) (base i) (d i)) →
      ∀ i, Jet n (eval p i) (eval q i) 0 (jac d i)

namespace System
variable (S : System I R)

def Good (n : ℕ) (p : I → R⟦X⟧) :=
  Start S.base p ∧ ∀ j ≤ n, row (S.eval p) j = 0

theorem first : S.Good 0 (fun i => C (S.base i)) := by
  have h : Start S.base (fun i => C (S.base i)) := fun i => constantCoeff_C _
  refine ⟨h,fun j hj => ?_⟩
  rw [Nat.eq_zero_of_le_zero hj]
  funext i
  rw [row,coeff_zero_eq_constantCoeff_apply]
  exact S.start _ h i

def adjust (n : ℕ) (p : I → R⟦X⟧) (d : I → R) : I → R⟦X⟧ :=
  fun i => p i + X^n * C (d i)

theorem adjust_jet {p : I → R⟦X⟧} (hp : Start S.base p) (n : ℕ) (d : I → R) (i : I) :
    Jet (n+1) (adjust (n+1) p d i) (p i) (S.base i) (d i) := by
  refine ⟨by simp [adjust,hp i],hp i,C (d i),?_,constantCoeff_C _⟩
  rw [adjust,add_sub_cancel_left]

def advance (n : ℕ) (p : I → R⟦X⟧) :=
  adjust (n+1) p (Classical.choose (S.onto (-row (S.eval p) (n+1))))

theorem advance_good {p : I → R⟦X⟧} {n : ℕ} (h : S.Good n p) :
    S.Good (n+1) (S.advance n p) := by
  let d := Classical.choose (S.onto (-row (S.eval p) (n+1)))
  have hd : S.jac d = -row (S.eval p) (n+1) := Classical.choose_spec (S.onto _)
  have hj := S.adjust_jet h.1 n d
  have g := S.jet _ (Nat.succ_pos n) _ _ _ hj
  refine ⟨fun i => (hj i).left, fun j hj' => ?_⟩
  funext i
  rcases lt_or_eq_of_le hj' with hlt|rfl
  · exact ((g i).lower j hlt).trans (congrFun (h.2 j (by omega)) i)
  have ht := (g i).top
  rw [hd,Pi.neg_apply,row, sub_eq_iff_eq_add,neg_add_cancel] at ht
  exact ht

def stage : ℕ → I → R⟦X⟧
  | 0 => fun i => C (S.base i)
  | n+1 => S.advance n (stage n)

theorem good (n : ℕ) : S.Good n (S.stage n) := by
  induction n with
  | zero => exact S.first
  | succ n ih => exact S.advance_good ih

theorem stable (k n : ℕ) (h : k ≤ n) (i : I) :
    coeff k (S.stage n i) = coeff k (S.stage k i) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [stage,advance,adjust,map_add,coeff_X_pow_mul',if_neg (by omega),add_zero]
    exact ih

def solution (i : I) := PowerSeries.mk (fun n => coeff n (S.stage n i))

theorem starts : Start S.base S.solution := by
  intro i
  rw [← coeff_zero_eq_constantCoeff_apply,solution,coeff_mk,coeff_zero_eq_constantCoeff_apply]
  exact (S.good 0).1 i

theorem solves : S.eval S.solution = 0 := by
  funext i
  apply PowerSeries.ext
  intro n
  let d := row S.solution (n+1) - row (S.stage n) (n+1)
  have h : ∀ j, Jet (n+1) (S.solution j) (S.stage n j) (S.base j) (d j) := by
    intro j
    refine Jet.of_coeff (S.starts j) ((S.good n).1 j) (fun k hk => ?_) rfl
    rw [solution, coeff_mk, S.stable k n (by omega) j]
  have he := S.jet _ (Nat.succ_pos n) _ _ _ h i
  rw [Pi.zero_apply, map_zero, he.lower n (Nat.lt_succ_self n)]
  exact congrFun ((S.good n).2 n le_rfl) i

end System
end ECSolve.Lift
