import ECSolve.PaperUniformizerCoeffRate

/-! Materialized RAM tables and an explicit order for the active theta slots. -/
namespace ECSolve.FineDigits.Newton.Formula.Setup
open Signed TraceRead ECIdentity Digits Finset
variable {g k h a n m : ℕ} {α : Type*}

def active (q : Fin k → Choice g) : List {i // (q i).isSome} :=
  ((List.finRange k).filter fun i => (q i).isSome).attachWith _ (by
    intro i hi
    exact (List.mem_filter.mp hi).2)

theorem active_mem (q : Fin k → Choice g) (i : {i // (q i).isSome}) : i ∈ active q := by
  simp [active,i.property]

theorem active_distinct (q : Fin k → Choice g) : (active q).Nodup :=
  List.nodup_attachWith.mpr (List.Nodup.filter _ (List.nodup_finRange _))

def activeOrder (q : Fin k → Choice g) : Fin (active q).length ≃ {i // (q i).isSome} where
  toFun := (active q).get
  invFun i := ⟨(active q).idxOf i,List.idxOf_lt_length_of_mem (active_mem q i)⟩
  left_inv i := Fin.ext (List.get_idxOf (active_distinct q) i)
  right_inv _ := List.idxOf_get _

def dim (h : ℕ) (q : Fin k → Choice g) := h+(active q).length+k*2

def layout (h : ℕ) (q : Fin k → Choice g) : Layout (Slots h q) (Fin k) (dim h q) :=
  (Expand.sumOrder (Expand.sumOrder (Equiv.refl _) (activeOrder q))
    (Expand.prodOrder (Equiv.refl _) finTwoEquiv)).symm

theorem dim_le (h : ℕ) (q : Fin k → Choice g) : dim h q ≤ h+3*k :=
  Signed.dimension q (layout h q)

/-- Build the list of active slots and reserve a linear search for
both directions of each layout lookup. -/
def layoutRun (h : ℕ) (q : Fin k → Choice g) :=
  (⟨layout h q, 32*(k+1)*(dim h q+1)⟩ : Run _)

/-- Read-only RAM vector. Each evaluator is run exactly once, and its value
is stored along with its tariff. -/
def tab (f : Fin n → Run α) : Run (Fin n → α) :=
  let t := Vector.ofFn f
  ⟨fun i => (t[i.val]).val,4+∑ i : Fin n, ((t[i.val]).cost+8)⟩

@[simp] theorem tab_val (f : Fin n → Run α) : (tab f).val = fun i => (f i).val := by
  funext i
  simp [tab]

def tariff (n c : ℕ) := 4+n*(c+8)

theorem tab_cost (f : Fin n → Run α) {C : ℕ} (hf : ∀ i, (f i).cost ≤ C) :
    (tab f).cost ≤ tariff n C := by
  simp only [tab,Vector.getElem_ofFn,Fin.eta,tariff]
  apply Nat.add_le_add_left
  apply (sum_le_sum (s := univ) (fun i _ => Nat.add_le_add_right (hf i) 8)).trans
  simp

def byOrder (e : Fin n ≃ α) {β : Type*} (f : α → Run β) : Run (α → β) :=
  let t := tab (fun i => f (e i))
  ⟨fun i => t.val (e.symm i),t.cost⟩

@[simp] theorem byOrder_val (e : Fin n ≃ α) {β : Type*} (f : α → Run β) :
    (byOrder e f).val = fun i => (f i).val := by
  simp [byOrder]

theorem byOrder_cost (e : Fin n ≃ α) {β : Type*} (f : α → Run β) {C : ℕ}
    (hf : ∀ i, (f i).cost ≤ C) : (byOrder e f).cost ≤ tariff n C :=
  tab_cost _ (fun _ => hf _)

def order (n : ℕ) : Fin (1+(n+n*n)) ≃ Index n :=
  (Expand.sumOrder finOneEquiv (Expand.sumOrder (Equiv.refl _)
    (Expand.prodOrder (Equiv.refl _) (Equiv.refl _)))).trans
    ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit _).symm)

end ECSolve.FineDigits.Newton.Formula.Setup
