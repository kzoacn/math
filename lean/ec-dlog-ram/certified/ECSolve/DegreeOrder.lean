import ECSolve.DegreeSystem
import ECSolve.ProjectOrder
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.FinRange

/-!
# Enumerating all recovery equations and unknowns

The only supplied enumeration is the list of marked columns. The same
Boolean order supplies the branch rows and the squarefree monomials.
-/

namespace ECSolve.Degree.System

open Finset ECSolve.Project

variable {ι K : Type*} [DecidableEq ι]

def subsets (s : List ι) : List (Finset ι) :=
  (branches s).map fun ε => (s.filter ε).toFinset

def terms (s : List ι) (k : ℕ) : List (Term ι k) :=
  (List.finRange (k+1)) ×ˢ (subsets s)

def rowList (s : List ι) (k : ℕ) : List (Row ι k) :=
  .inl () :: ((branches s) ×ˢ (List.finRange (2*k+1))).map Sum.inr

def colList (s : List ι) (k : ℕ) : List (Col ι k) :=
  [true,false] ×ˢ (terms s k)

theorem terms_length (s : List ι) (k : ℕ) : (terms s k).length = (k+1)*2^s.length := by
  rw [terms, List.length_product, List.length_finRange, subsets, List.length_map, branches_length]

theorem rowList_length (s : List ι) (k : ℕ) :
    (rowList s k).length = 1 + 2^s.length * (2*k+1) := by
  rw [rowList, List.length_cons, List.length_map, List.length_product, branches_length,
    List.length_finRange, Nat.add_comm]

theorem colList_length (s : List ι) (k : ℕ) :
    (colList s k).length = 2*((k+1)*2^s.length) := by
  rw [colList, List.length_product, terms_length]
  rfl

variable {s : List ι} (h : Layout s) {k : ℕ}
include h

theorem subset_mem (a : Finset ι) : a ∈ subsets s := by
  obtain ⟨ε, hε, he⟩ := branches_cover s (fun i => decide (i ∈ a))
  refine List.mem_map.mpr ⟨ε, hε, ?_⟩
  ext i
  simp [h.covers i, he i (h.covers i)]

theorem term_mem (a : Term ι k) : a ∈ terms s k :=
  List.mem_product.mpr ⟨List.mem_finRange a.1, subset_mem h a.2⟩

theorem row_mem (i : Row ι k) : i ∈ rowList s k := by
  rcases i with ⟨⟨⟩⟩|⟨ε,j⟩
  · exact List.mem_cons_self ..
  obtain ⟨δ,hδ,he⟩ := branches_cover s ε
  have hd : δ = ε := funext fun i => he i (h.covers i)
  subst δ
  exact List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨(ε,j), List.mem_product.mpr ⟨hδ, List.mem_finRange j⟩, rfl⟩)

theorem col_mem (j : Col ι k) : j ∈ colList s k := by
  apply List.mem_product.mpr
  exact ⟨by cases j.1 <;> simp, term_mem h j.2⟩

variable [Fintype ι]

theorem terms_set (k : ℕ) : (terms s k).toFinset = univ := by
  ext a
  exact iff_of_true (List.mem_toFinset.mpr (term_mem h a)) (mem_univ _)

theorem terms_nodup (k : ℕ) : (terms s k).Nodup := by
  rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
  change (terms s k).toFinset.card = (terms s k).length
  rw [terms_set h, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset,
    terms_length, h.length]

theorem terms_sum [AddCommMonoid K] (k : ℕ) (f : Term ι k → K) :
    ((terms s k).map f).sum = ∑ a, f a := by
  rw [← List.sum_toFinset f (terms_nodup h k), terms_set h]

end ECSolve.Degree.System
