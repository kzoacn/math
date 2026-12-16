import ECSolve.PaperIntegrationCostBoxes

/-! The short-circuit scans stop within different prefixes of a single pool.
Their counters are invariant under appending unused candidates. -/
namespace ECSolve.Integration
open Expand Expand.Dense TraceRead ECIdentity ECIdentity.Digits Degree
attribute [local instance] Pullback.colOrder
variable {L : Type*} [Field L] [DecidableEq L] {B d N K : ℕ}
    {w : Word B d} {ξ : L}

theorem scan_append {α : Type*} (p : α → Run Bool) (xs ys : List α)
    (h : (scan p xs).val ≠ none) : scan p (xs ++ ys) = scan p xs := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons x xs ih =>
    rw [List.cons_append,scan,scan]
    by_cases ht : (p x).val = true
    · simp [ht]
    have he : (scan p xs).val ≠ none := by simpa [scan,ht] using h
    simp [ht, ih he]

theorem scan_prefix {α : Type*} (p : α → Run Bool) (xs : List α) (n : ℕ)
    (h : (scan p (xs.take n)).val ≠ none) : scan p xs = scan p (xs.take n) := by
  have he := scan_append p (xs.take n) (xs.drop n) h
  rwa [List.take_append_drop] at he

theorem generator_short (pool : List L) (hp : pool.Nodup) (hl : N^2+2 ≤ pool.length) :
    (generator N pool).cost ≤ 2+(N^2+2)*(8+15*N+6) := by
  let small := pool.take (N^2+2)
  have he : small.length = N^2+2 := List.length_take_of_le hl
  obtain ⟨x,hx,_⟩ := Geometric.find_node small (hp.sublist (List.take_sublist _ _)) he.ge
  have hn : (generator N small).val ≠ none := by rw [(generator_spec _ _).1,hx]; simp
  have h : generator N pool = generator N small := scan_prefix _ pool _ hn
  rw [h]
  exact (generator_spec N small).2.trans_eq (by rw [he])

def shiftLimit (d K N : ℕ) := N*((K+1)*edgeSlots d)+2

theorem row_short (init : EdgeSlot d → Run (List L)) (solve : List L → Request w → Run L)
    (pool : List L) (hp : pool.Nodup) (hs : shiftLimit d K N ≤ pool.length)
    (hξ : ξ ≠ 0) (sep : Geometric.Separated ξ N) (hk : K < N)
    (hu : ∀ i, input init i ≠ 0) (hd : ∀ i, (input init i).natDegree ≤ K+1)
    {A C : ℕ} (hi : ∀ i, (init i).cost ≤ A) (hl : ∀ i, (init i).val.length ≤ K+2)
    (hc : ∀ b : EdgeSlot d → L, (∀ i, b i ≠ 0) →
      ∀ req, (solve ((slots d).list.map b) req).cost ≤ C) :
    (scannedRow ξ N K pool init solve).cost ≤
      scanRowWork d K N (shiftLimit d K N) A C := by
  let small := pool.take (shiftLimit d K N)
  let ps := (tabulate init (slots d).list).val
  have he : small.length = shiftLimit d K N := List.length_take_of_le hs
  have hn : small.Nodup := hp.sublist (List.take_sublist _ _)
  obtain ⟨x,hx,_⟩ := chooseShift_spec ξ init small hn he.ge hξ hu hd
  have ht : (shiftScan ξ N ps small).val ≠ none := by
    rw [(shift_spec ξ N small init hl).1,hx]
    simp
  have h : shiftScan ξ N ps pool = shiftScan ξ N ps small := scan_prefix _ pool _ ht
  have hh := (scannedRow_spec init solve small hn he.ge hξ sep hk hu hd hi hl hc).2
  rw [he] at hh
  unfold scannedRow at hh ⊢
  unfold ps at h
  dsimp only at hh ⊢
  rw [h]
  exact hh

def shortWork (d K N A C : ℕ) :=
  2+(N^2+2)*(8+15*N+6)+(2+2^(Columns.indices d).length*
    (scanRowWork d K N (shiftLimit d K N) A C+4+6))+6

theorem table_short {pool : List L} (hp : pool.Nodup)
    (init : Signs d → EdgeSlot d → Run (List L)) (solve : List L → Request w → Run L)
    (hl : N^2+2 ≤ pool.length) (hs : shiftLimit d K N ≤ pool.length) (hk : K < N)
    (hu : ∀ ε i, input (init ε) i ≠ 0)
    (hd : ∀ ε i, (input (init ε) i).natDegree ≤ K+1)
    {A C : ℕ} (hi : ∀ ε i, (init ε i).cost ≤ A)
    (hlen : ∀ ε i, (init ε i).val.length ≤ K+2)
    (hc : ∀ b : EdgeSlot d → L, (∀ i, b i ≠ 0) →
      ∀ req, (solve ((slots d).list.map b) req).cost ≤ C) :
    (table N K pool init solve).cost ≤ shortWork d K N A C := by
  obtain ⟨g,he,hξ,sep⟩ := Geometric.find_node pool hp hl
  simp only [table,(generator_spec N pool).1,he,Option.getD_some]
  unfold shortWork
  rw [← Project.branches_length]
  apply Nat.add_le_add_right
  apply Nat.add_le_add (generator_short pool hp hl)
  apply tabulate_cost
  intro ε _
  exact Nat.add_le_add_right (row_short _ solve pool hp hs hξ sep hk (hu ε) (hd ε)
    (hi ε) (hlen ε) hc) _

end ECSolve.Integration
