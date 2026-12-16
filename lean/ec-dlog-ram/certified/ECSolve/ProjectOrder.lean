import ECSolve.Project

/-!
# A sequential order for the branch table

The first listed coordinate varies fastest, true before false. Adjacent
rows then differ only at that coordinate. Contracting them removes the
first column and leaves the same convention on the smaller table.
-/

namespace ECSolve.Project
open Finset Function

variable {ι : Type*} [DecidableEq ι]

structure Layout (s : List ι) : Prop where
  nodup : s.Nodup
  covers (i : ι) : i ∈ s

def branches : List ι → List (ι → Bool)
  | [] => [fun _ => false]
  | i :: s => (branches s).flatMap fun ε => [update ε i true, update ε i false]

theorem branches_length (s : List ι) : (branches s).length = 2 ^ s.length := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [branches,List.length_cons,pow_succ,← ih]
    induction branches s with
    | nil => rfl
    | cons a t ht =>
      rw [List.flatMap_cons,List.length_append,ht]
      simp only [List.length_cons,List.length_nil]
      omega

theorem branches_cover (s : List ι) (ε : ι → Bool) :
    ∃ δ ∈ branches s, ∀ i ∈ s, δ i = ε i := by
  induction s with
  | nil => exact ⟨fun _ => false, List.mem_singleton_self _, by simp⟩
  | cons i s ih =>
    obtain ⟨δ,hδ,h⟩ := ih
    refine ⟨update δ i (ε i),List.mem_flatMap.mpr ⟨δ,hδ,?_⟩,?_⟩
    · cases ε i <;> simp
    · intro j hj
      by_cases he : j = i
      · subst j; exact update_self ..
      · rw [update_of_ne he]
        exact h j ((List.mem_cons.mp hj).resolve_left he)

namespace Layout
variable [Fintype ι] {s : List ι} (h : Layout s)
include h

theorem toFinset : s.toFinset = univ := by
  ext i
  exact iff_of_true (List.mem_toFinset.mpr (h.covers i)) (mem_univ i)

theorem length : s.length = Fintype.card ι := by
  rw [← List.toFinset_card_of_nodup h.nodup,h.toFinset,card_univ]

theorem branches_set : (branches s).toFinset = univ := by
  ext ε
  obtain ⟨δ,hδ,he⟩ := branches_cover s ε
  have : δ = ε := funext fun i => he i (h.covers i)
  exact iff_of_true (List.mem_toFinset.mpr (this ▸ hδ)) (mem_univ ε)

theorem branches_nodup : (branches s).Nodup := by
  rw [← Multiset.coe_nodup,← Multiset.toFinset_card_eq_card_iff_nodup]
  change (branches s).toFinset.card = (branches s).length
  rw [h.branches_set,card_univ,Fintype.card_fun,Fintype.card_bool,branches_length,h.length]

theorem prod {A : Type*} [CommMonoid A] (z : ι → A) :
    (s.map z).prod = ∏ i, z i := by
  rw [← List.prod_toFinset z h.nodup,h.toFinset]

end Layout

section Mix
variable {A : Type*} [CommSemiring A] (B : ι → Bool → A) (u : (ι → Bool) → A)

def mix (s : List ι) :=
  ((branches s).map fun ε => (s.map fun i => B i (ε i)).prod * u ε).sum

theorem mix_cons {s : List ι} {i : ι} (hi : i ∉ s) :
    mix B u (i :: s) =
      mix B (fun ε => B i true * u (update ε i true) + B i false * u (update ε i false)) s := by
  have he (ε : ι → Bool) (b : Bool) :
      (s.map fun j => B j (update ε i b j)) = (s.map fun j => B j (ε j)) := by
    apply List.map_congr_left
    intro j hj
    rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
  unfold mix
  rw [branches]
  induction branches s with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.prod_cons,
      update_self,he,add_zero]
    ring

theorem Layout.mix_eq [Fintype ι] {s : List ι} (h : Layout s) :
    mix B u s = ∑ ε, (∏ i, B i (ε i)) * u ε := by
  rw [mix,← List.sum_toFinset _ h.branches_nodup,h.branches_set]
  exact sum_congr rfl fun ε _ => congrArg (· * u ε) (h.prod _)

end Mix
end ECSolve.Project
