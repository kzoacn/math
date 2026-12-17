import ECSolve.Height
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Linear equations for rational recovery

The true common denominator need not be computed. Both unknowns use
the finite family of squarefree ordinate monomials of weight at most k.
The true column denotes the denominator and the false column denotes
the numerator. One extra row normalizes the denominator at the destination.
-/

namespace ECSolve.Degree.System

open Finset PowerSeries

abbrev Term (ι : Type*) (k : ℕ) := Fin (k+1) × Finset ι
abbrev Row (ι : Type*) (k : ℕ) := Unit ⊕ ((ι → Bool) × Fin (2*k+1))
abbrev Col (ι : Type*) (k : ℕ) := Bool × Term ι k

variable {ι K R : Type*} {k : ℕ}

def fits (a : Term ι k) := a.1.val + 2*a.2.card ≤ k

instance (a : Term ι k) : Decidable (fits a) := by unfold fits; infer_instance

def term [CommRing R] (t : R) (y : ι → R) (a : Term ι k) : R :=
  if fits a then t^a.1.val * ∏ i ∈ a.2, y i else 0

section
variable [CommRing K]

def rhs : Row ι k → K
  | .inl _ => 1
  | .inr _ => 0

noncomputable def matrix (y₀ : ι → K) (Y : ι → Bool → PowerSeries K)
    (u : (ι → Bool) → PowerSeries K) : Row ι k → Col ι k → K
  | .inl _, (b,a) => if b then term 1 y₀ a else 0
  | .inr (ε,n), (b,a) => coeff n.val
      (term X (fun i => Y i (ε i)) a * (if b then u ε else -1))

def read [Fintype ι] (y₀ : ι → K) (x : Col ι k → K) : K :=
  ∑ a, term 1 y₀ a * x (false,a)

end

theorem rows (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Fintype.card (Row ι k) = 1 + 2^Fintype.card ι * (2*k+1) := by
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

theorem cols (ι : Type*) [Fintype ι] (k : ℕ) :
    Fintype.card (Col ι k) = 2 * ((k+1) * 2^Fintype.card ι) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_finset]

end ECSolve.Degree.System
