import ECSolve.JetBases
import ECSolve.ExpandExplicit

/-!
# Slot representatives for digit edges

The legacy specification uses a choice of equivalence for its external
labels. The first theorem is for coefficients supplied in that order.
The second program reads coefficients by their original labels using the
explicit equivalence of `Expand.labelOrder`. Its returned rows can be
passed directly to the dense prefix program.

The operation counts treat the marked data and scalar arrays as input
registers. They include the dense coefficient arithmetic and row writes.
-/

namespace ECSolve.Jet.Input

open TraceRead PowerSeries ECIdentity ECIdentity.Digits

attribute [local instance] Pullback.colOrder

variable {L : Type*} [Field L] {d K : ℕ} {z : Col d → L} {o : Col d}
    {A : Input (Col d) L} {P : Chart.Path z o}

/-- The raw representative, before adding the interpolation guard. -/
theorem Rep.branch_raw (h : A.Rep P K) (hs : Chart.Seeds z o)
    (c : Edge.Label d → Lˣ) (i : Expand.EdgeSlot d) :
    Dense.decode (A.raw z o (fun j => (c (Edge.label d j)).val) K i).val =
      trunc (K+1) (Expand.slotSeries (P.main hs).t (Expand.branchBases P hs c) i) :=
  h.raw hs (c ∘ Edge.label d) i

theorem Rep.branch (h : A.Rep P K) (hs : Chart.Seeds z o)
    (c : Edge.Label d → Lˣ) (i : Expand.EdgeSlot d) :
    Dense.decode (A.guarded z o (fun j => (c (Edge.label d j)).val) K i).val =
      Expand.branchSlots P hs c K i :=
  h.guarded hs (c ∘ Edge.label d) i

def ordered (A : Input (Col d) L) (z : Col d → L) (o : Col d)
    (c : Edge.Label d → L) (K : ℕ) (i : Expand.EdgeSlot d) : Run (List L) :=
  let r := A.guarded z o (c ∘ Expand.labelOrder d) K i
  ⟨r.val,r.cost + 256⟩

theorem Rep.ordered (h : A.Rep P K) (hs : Chart.Seeds z o)
    (c : Edge.Label d → Lˣ) (i : Expand.EdgeSlot d) :
    Dense.decode (A.ordered z o (fun j => (c j).val) K i).val =
      Expand.orderedSlots P hs c K i :=
  h.guarded hs (c ∘ Expand.labelOrder d) i

theorem ordered_length (A : Input (Col d) L) (z : Col d → L) (o : Col d)
    (c : Edge.Label d → L) (K : ℕ) (i : Expand.EdgeSlot d) :
    (A.ordered z o c K i).val.length ≤ K+2 :=
  A.guarded_length z o (c ∘ Expand.labelOrder d) K i

def rowWork (K : ℕ) := 7000000*(K+1)^7+256

theorem ordered_cost (A : Input (Col d) L) (z : Col d → L) (o : Col d)
    (c : Edge.Label d → L) (K : ℕ) (i : Expand.EdgeSlot d) :
    (A.ordered z o c K i).cost ≤ rowWork K :=
  Nat.add_le_add_right (A.guarded_cost z o (c ∘ Expand.labelOrder d) K i) 256

def table (A : Input (Col d) L) (z : Col d → L) (o : Col d)
    (c : Edge.Label d → L) (K : ℕ) : Run (List (List L)) :=
  Expand.Dense.tabulate (A.ordered z o c K) (Expand.slots d).list

theorem Rep.table (h : A.Rep P K) (hs : Chart.Seeds z o) (c : Edge.Label d → Lˣ) :
    (A.table z o (fun i => (c i).val) K).val.map Dense.decode =
      (Expand.slots d).list.map (Expand.orderedSlots P hs c K) := by
  rw [Input.table,Expand.Dense.tabulate_val,List.map_map]
  exact congrArg (fun f => (Expand.slots d).list.map f) (funext (h.ordered hs c))

theorem table_length (A : Input (Col d) L) (z : Col d → L) (o : Col d)
    (c : Edge.Label d → L) (K : ℕ) :
    (A.table z o c K).val.length = Expand.edgeSlots d := by
  rw [table,Expand.Dense.tabulate_val,List.length_map,Expand.Dense.Order.length,
    Expand.edge_slot_count]

theorem table_cost (A : Input (Col d) L) (z : Col d → L) (o : Col d)
    (c : Edge.Label d → L) (K : ℕ) :
    (A.table z o c K).cost ≤ 2 + Expand.edgeSlots d * (rowWork K+6) := by
  rw [← Expand.edge_slot_count,← (Expand.slots d).length]
  exact Expand.Dense.tabulate_cost _ _ (fun i _ => A.ordered_cost z o c K i)

end ECSolve.Jet.Input
