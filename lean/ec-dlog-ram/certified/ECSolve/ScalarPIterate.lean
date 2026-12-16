import ECSolve.ScalarPInput
import ECSolve.ScalarLists

/-!
# Certified iteration through a varying finite index type

A supplied list program can be used to compute the cardinality, to
check all entries, or to run a sum or product. The iteration proofs
translate the algebraic expressions to list programs explicitly.
-/

namespace ECSolve.Scalar

open Finset ECSolve.TraceCRT.BinaryPT

variable {I : Type} {X : I → Tree} {β A : I → Type}
    [∀ i, Pack (β i)] [∀ i, Pack (A i)] {n : I → ℕ}

theorem PEnumerable.fin (hn : P X n) (hs : Small X n) :
    PEnumerable X (fun i => Fin (n i)) :=
  ⟨_, hn.finRange hs, fun _ => ⟨List.nodup_finRange _, List.mem_finRange⟩⟩

private theorem list_full {α : Type} [Fintype α] [DecidableEq α]
    {xs : List α} (hc : ∀ a, a ∈ xs) : xs.toFinset = univ :=
  eq_univ_of_forall fun a => List.mem_toFinset.mpr (hc a)

namespace PEnumerable

theorem all (e : PEnumerable X β)
    {q : ∀ i, β i → Prop} [∀ i, DecidablePred (q i)] [∀ i, Decidable (∀ j, q i j)]
    (h : PF X (fun i j => decide (q i j))) :
    P X (fun i => decide (∀ j, q i j)) := by
  obtain ⟨xs,hxs,hc⟩ := e
  have hh := hxs.all (p := fun i j => decide (q i j)) (fun {_ _ _} s {_} _ hx => h s hx)
  refine hh.congr fun i => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun a j => a j ((hc i).2 j),fun a j _ => a j⟩

variable [∀ i, Fintype (β i)]

theorem size (e : PEnumerable X β) :
    P X (fun i => Fintype.card (β i)) ∧ Small X (fun i => Fintype.card (β i)) := by
  classical
  obtain ⟨xs,hxs,hc⟩ := e
  have he (i : I) : (xs i).length = Fintype.card (β i) := by
    rw [← List.toFinset_card_of_nodup (hc i).1, list_full (hc i).2, card_univ]
  exact ⟨hxs.length.congr he, hxs.length_small.congr he⟩

theorem sum [∀ i, AddCommMonoid (A i)] (e : PEnumerable X β)
    {f : ∀ i, β i → A i} (hf : PF X f)
    (hs : ∀ {xs : ∀ i, List (A i)}, P X xs → P X (fun i => (xs i).sum)) :
    P X (fun i => ∑ a, f i a) := by
  classical
  obtain ⟨xs,hxs,hc⟩ := e
  refine (hs (hxs.map (f := f) (fun {_ _ _} s {_} _ hx => hf s hx))).congr fun i => ?_
  rw [← List.sum_toFinset _ (hc i).1, list_full (hc i).2]

theorem prod [∀ i, CommMonoid (A i)] (e : PEnumerable X β)
    {f : ∀ i, β i → A i} (hf : PF X f)
    (hs : ∀ {xs : ∀ i, List (A i)}, P X xs → P X (fun i => (xs i).prod)) :
    P X (fun i => ∏ a, f i a) := by
  classical
  obtain ⟨xs,hxs,hc⟩ := e
  refine (hs (hxs.map (f := f) (fun {_ _ _} s {_} _ hx => hf s hx))).congr fun i => ?_
  rw [← List.prod_toFinset _ (hc i).1, list_full (hc i).2]

end PEnumerable

theorem sum_range_bits [∀ i, AddCommMonoid (A i)] {f : ∀ i, ℕ → A i}
    (hn : P X n) (hs : Small X n)
    (hadd : ∀ {xs : ∀ i, List (A i)}, P X xs → P X (fun i => (xs i).sum))
    (hf : ∀ {J : Type} {Y : J → Tree} {ι : J → I}, Sub X Y ι →
      ∀ {a : J → ℕ}, P Y a → (∀ j, a j < n (ι j)) → P Y (fun j => f (ι j) (a j))) :
    P X (fun i => ∑ a ∈ range (n i), f i a) := by
  refine ((PEnumerable.fin hn hs).sum (f := fun i a => f i a.val) ?_ hadd).congr ?_
  · intro J Y ι s a ha
    exact hf s ha.finVal (fun j => (a j).isLt)
  · exact fun i => Fin.sum_univ_eq_sum_range (f i) (n i)

end ECSolve.Scalar
