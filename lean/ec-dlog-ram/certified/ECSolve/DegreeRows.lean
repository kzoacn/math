import ECSolve.DegreeBasis

/-!
# Meaning of each recovery equation

The rows of the linear system are exactly a normalization and one
jet equality per branch. The readout is evaluation of the numerator
at the destination.
-/

noncomputable section
namespace ECSolve.Degree.System

open Finset PowerSeries
open ECIdentity.Uniqueness (cut)
open ECIdentity.TateAddition (cut_eq_iff)

variable {ι K R S : Type*} {k : ℕ}

theorem map_term [CommRing R] [CommRing S] (f : R →+* S) (t : R) (y : ι → R) (a : Term ι k) :
    f (term t y a) = term (f t) (f ∘ y) a := by
  unfold term
  split
  · rw [map_mul, map_pow, map_prod]
    rfl
  exact map_zero _

variable [Field K] [Fintype ι] (y₀ : ι → K) (Y : ι → Bool → K⟦X⟧)
    (u : (ι → Bool) → K⟦X⟧) (x : Col ι k → K)

def value (b : Bool) := synth (Project.vars y₀ Y) (fun a => x (b,a))

theorem value_poly (b : Bool) : Height.Poly (Project.vars y₀ Y) k (value y₀ Y x b) :=
  synth_poly _ _

theorem fst_value (b : Bool) :
    (value y₀ Y x b).1 = ∑ a, term 1 y₀ a * x (b,a) := by
  let f : Project.Ring ι K →+* K := RingHom.fst _ _
  change f (synth (Project.vars y₀ Y) _) = _
  rw [synth, map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_mul, map_term]; rfl

theorem snd_value (b : Bool) (ε : ι → Bool) :
    (value y₀ Y x b).2 ε = ∑ a, term X (fun i => Y i (ε i)) a * C (x (b,a)) := by
  let f : Project.Ring ι K →+* K⟦X⟧ :=
    (Pi.evalRingHom (fun _ : ι → Bool => K⟦X⟧) ε).comp (RingHom.snd _ _)
  change f (synth (Project.vars y₀ Y) _) = _
  rw [synth, map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_mul, map_term]; rfl

theorem read_eq : read y₀ x = (value y₀ Y x false).1 := (fst_value y₀ Y x false).symm

theorem first_row :
    (∑ j, matrix y₀ Y u (.inl ()) j * x j) = (value y₀ Y x true).1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, fst_value]
  simp [matrix]

theorem branch_row (ε : ι → Bool) (n : Fin (2*k+1)) :
    (∑ j, matrix y₀ Y u (.inr (ε,n)) j * x j) =
      coeff n.val ((value y₀ Y x true).2 ε * u ε - (value y₀ Y x false).2 ε) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, snd_value, snd_value, sum_mul,
    map_sub, map_sum, map_sum, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [matrix, if_pos rfl, mul_right_comm _ (C _), coeff_mul_C]
  · refine sum_congr rfl fun j _ => ?_
    simp only [matrix, Bool.false_eq_true, if_false, mul_neg_one, map_neg, neg_mul, coeff_mul_C]

def Solves : Prop := ∀ i, ∑ j, matrix y₀ Y u i j * x j = rhs i

theorem solves_iff :
    Solves y₀ Y u x ↔
      (value y₀ Y x true).1 = 1 ∧
      ∀ ε, cut K (2*k) ((value y₀ Y x true).2 ε * u ε) =
        cut K (2*k) ((value y₀ Y x false).2 ε) := by
  constructor
  · intro h
    refine ⟨(first_row y₀ Y u x).symm.trans (h (.inl ())), ?_⟩
    intro ε
    rw [cut_eq_iff]
    intro n hn
    have he := h (.inr (ε,⟨n,hn⟩))
    rw [branch_row, rhs, map_sub, sub_eq_zero] at he
    exact he
  · rintro ⟨h₀,h⟩ (⟨⟨⟩⟩|⟨ε,n⟩)
    · rw [first_row, h₀, rhs]
    rw [branch_row, rhs, map_sub, sub_eq_zero]
    exact (cut_eq_iff _ _ _).mp (h ε) n n.isLt

end ECSolve.Degree.System
