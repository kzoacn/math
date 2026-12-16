import ECSolve.PaperIntegrationShift

/-! Instrumentation for deterministic scans. The unit is one field operation
(including a field power), RAM access, index operation or list operation. -/
namespace ECSolve.Integration
open Expand Expand.Dense TraceRead ECIdentity ECIdentity.Digits
attribute [local instance] Pullback.colOrder
variable {L : Type*} [Field L] [DecidableEq L] {d N K : ℕ}

def scan {α : Type*} (p : α → Run Bool) : List α → Run (Option α)
  | [] => ⟨none,2⟩
  | x::xs =>
    let t := p x
    if t.val then ⟨some x,t.cost+6⟩ else
      let r := scan p xs
      ⟨r.val,t.cost+r.cost+6⟩

theorem scan_spec {α : Type*} (p : α → Run Bool) (f : α → Bool) (xs : List α)
    (C : ℕ) (h : ∀ x, (p x).val = f x ∧ (p x).cost ≤ C) :
    (scan p xs).val = xs.find? f ∧ (scan p xs).cost ≤ 2+xs.length*(C+6) := by
  induction xs with
  | nil => exact ⟨rfl,by simp [scan]⟩
  | cons x xs ih =>
    have ht := (h x).2
    simp only [scan,List.find?_cons,(h x).1,List.length_cons,Nat.succ_mul]
    cases f x <;> simp [ih.1] <;> omega

def allSteps (p : ℕ → Run Bool) : List ℕ → Run Bool
  | [] => ⟨true,2⟩
  | j::js =>
    let t := p j
    if t.val then
      let r := allSteps p js
      ⟨r.val,t.cost+r.cost+6⟩
    else ⟨false,t.cost+6⟩

theorem steps_spec (p : ℕ → Run Bool) (f : ℕ → Bool) (xs : List ℕ)
    (C : ℕ) (h : ∀ j, (p j).val = f j ∧ (p j).cost ≤ C) :
    (allSteps p xs).val = xs.all f ∧ (allSteps p xs).cost ≤ 2+xs.length*(C+6) := by
  induction xs with
  | nil => exact ⟨rfl,by simp [allSteps]⟩
  | cons x xs ih =>
    have ht := (h x).2
    simp only [allSteps,List.all_cons,(h x).1,List.length_cons,Nat.succ_mul]
    cases f x <;> simp [ih.1] <;> omega

def generator (N : ℕ) (pool : List L) : Run (Option L) :=
  scan (fun x =>
    let r := allSteps (fun j => ⟨decide (x^(j+1) ≠ 1),5⟩) (List.range N)
    ⟨decide (x ≠ 0) && r.val, r.cost+4*N+6⟩) pool

theorem generator_spec (N : ℕ) (pool : List L) :
    (generator N pool).val = pool.find? (Geometric.test N) ∧
    (generator N pool).cost ≤ 2+pool.length*(8+15*N+6) := by
  apply scan_spec
  intro x
  obtain ⟨he,hc⟩ := steps_spec (fun j => ⟨decide (x^(j+1) ≠ 1),5⟩)
    (fun j => decide (x^(j+1) ≠ 1)) (List.range N) 5 (fun _ => ⟨rfl,le_rfl⟩)
  rw [List.length_range] at hc
  simp only [Geometric.test,he,true_and]
  omega

def shiftScan (ξ : L) (N : ℕ) (ps : List (List L)) (pool : List L) : Run (Option L) :=
  scan (fun a =>
    let r := allSteps (fun j =>
      let s := test (point ξ a j) ps
      ⟨decide (s.val ≠ 0),s.cost+8⟩) (List.range N)
    ⟨decide (a ≠ 0) && r.val,r.cost+4*N+6⟩) pool

def shiftWork (d K N P : ℕ) :=
  2+P*((2+N*((2+edgeSlots d*(7*(K+2)+8)+8)+6)+4*N+6)+6)

theorem shift_spec (ξ : L) (N : ℕ) (pool : List L) (init : EdgeSlot d → Run (List L))
    (hl : ∀ i, (init i).val.length ≤ K+2) :
    let ps := (tabulate init (slots d).list).val
    (shiftScan ξ N ps pool).val = chooseShift ξ init N pool ∧
    (shiftScan ξ N ps pool).cost ≤ shiftWork d K N pool.length := by
  let ps := (tabulate init (slots d).list).val
  have hp : ∀ p ∈ ps, p.length ≤ K+2 := by
    unfold ps
    rw [tabulate_val]
    intro p h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact hl i
  have he : ps.length = edgeSlots d := by
    simp only [ps,tabulate_val,List.length_map,Order.length,edge_slot_count]
  apply scan_spec
  intro a
  obtain ⟨hv,hc⟩ := steps_spec (fun j =>
    let s := test (point ξ a j) ps
    ⟨decide (s.val ≠ 0),s.cost+8⟩) (fun j => decide ((test (point ξ a j) ps).val ≠ 0))
    (List.range N) (2+edgeSlots d*(7*(K+2)+8)+8) (by
      intro j
      exact ⟨rfl,Nat.add_le_add_right (by rw [← he]; exact test_cost _ _ hp) _⟩)
  rw [List.length_range] at hc
  exact ⟨congrArg (decide (a ≠ 0) && ·) hv, Nat.add_le_add_right (Nat.add_le_add_right hc _) _⟩

end ECSolve.Integration
