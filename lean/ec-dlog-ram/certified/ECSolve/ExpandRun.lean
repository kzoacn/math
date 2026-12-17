import ECSolve.ExpandScan

/-!
# Charged scan and interpolation on dense input tables

The two callbacks compute a slot row and answer a scalar query.  Bounds
on each callback are explicit hypotheses.  In particular no charge is
inferred from the number of points in a quadratic box.
-/

namespace ECSolve.Expand.Dense

open Finset Polynomial ECSolve.TraceRead ECSolve.TraceRead.Dense

variable {α β L : Type*} [Field L] [DecidableEq L]

def run (K D : ℕ) (pool : List L) (slots : Order β) (init : β → Run (List L))
    (queries : Order α) (solve : List L → α → Run L) : Run (List L) :=
  let p := tabulate init slots.list
  let g := select (nodeCount K D) p.val pool
  let t := lagrange (K+1) g.val (replies p.val queries.list solve)
  ⟨t.val, p.cost + g.cost + t.cost + 8⟩

def work (K D P S Q A C : ℕ) : ℕ :=
  let n := nodeCount K D
  let v := S * (7*(K+2)+8)
  (2 + S*(A+6)) + (P*(10+v) + 5*n + 9) +
    (n*((9+v+Q*(C+6)) + 75*(n+1)^2) + 5*(K+1) + 10) + 8

theorem run_len (K D : ℕ) (pool : List L) (slots : Order β) (init : β → Run (List L))
    (queries : Order α) (solve : List L → α → Run L) :
    (run K D pool slots init queries solve).val.length ≤ K+1 :=
  lagrange_len _ _ _

theorem lagrange_val {n : ℕ} {xs : List L} (hn : xs.Nodup) (f : L → Run L) :
    decode (lagrange n xs f).val =
      PowerSeries.trunc n (Lagrange.interpolate xs.toFinset id (fun x => (f x).val) :
        PowerSeries L) := by
  ext i
  rw [PowerSeries.coeff_trunc, Polynomial.coeff_coe]
  split
  · exact lagrange_coeff hn f i ‹_›
  · exact coeff_vanish _ _ ((lagrange_len _ _ _).trans (by omega))

variable [Fintype α] [Fintype β] {K D : ℕ} {pool : List L}
    (slots : Order β) (init : β → Run (List L))
    (queries : Order α) (solve : List L → α → Run L)

noncomputable def input (init : β → Run (List L)) : β → L[X] :=
  decode ∘ (fun i => (init i).val)

theorem run_val (hn : pool.Nodup) :
    decode (run K D pool slots init queries solve).val =
      PowerSeries.trunc (K+1) (Lagrange.interpolate (nodes K D pool (input init)) id
        (fun x => ∑ a, (solve (slots.list.map (scalar (input init) x)) a).val) :
          PowerSeries L) := by
  simp only [run, tabulate_val]
  rw [lagrange_val (select_distinct _ _ hn), select_nodes]
  simp only [replies_val, input]

theorem run_cost {A C : ℕ}
    (ha : ∀ i, (init i).cost ≤ A) (hl : ∀ i, (init i).val.length ≤ K+2)
    (hc : ∀ x ∈ nodes K D pool (input init), ∀ a,
      (solve (slots.list.map (scalar (input init) x)) a).cost ≤ C) :
    (run K D pool slots init queries solve).cost ≤
      work K D pool.length (Fintype.card β) (Fintype.card α) A C := by
  let ps := slots.list.map fun i => (init i).val
  let xs := (select (nodeCount K D) ps pool).val
  let N := 9 + ps.length * (7*(K+2)+8) + queries.list.length * (C+6)
  have hp (p : List L) (h : p ∈ ps) : p.length ≤ K+2 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact hl i
  have hx : xs.toFinset = nodes K D pool (input init) :=
    select_nodes K D slots (fun i => (init i).val) pool
  have hr : ∀ x ∈ xs, (replies ps queries.list solve x).cost ≤ N := by
    intro x h
    have hx' : x ∈ nodes K D pool (input init) := by
      rw [← hx]
      exact List.mem_toFinset.mpr h
    apply replies_cost ps queries.list solve x hp
    intro a _
    rw [show (tabulate (horner x) ps).val = slots.list.map (scalar (input init) x)
      from vector_val slots (fun i => (init i).val) x]
    exact hc x hx' a
  have h₁ := tabulate_cost init slots.list (fun i _ => ha i)
  have h₂ := select_cost (nodeCount K D) ps pool hp
  have h₃ := lagrange_cost (K+1) xs (replies ps queries.list solve) hr
  have h₄ : xs.length ≤ nodeCount K D := select_len _ _ _
  have h₅ : xs.length * (N + 75*(xs.length+1)^2) ≤
      nodeCount K D * (N + 75*(nodeCount K D+1)^2) :=
    Nat.mul_le_mul h₄ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h₄) _)) _)
  have h₆ := h₃.trans (Nat.add_le_add_right (Nat.add_le_add_right h₅ _) _)
  have h₇ := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₆) 8
  simpa only [work, run, N, xs, ps, tabulate_val, List.length_map, slots.length, queries.length]
    using h₇

end ECSolve.Expand.Dense
