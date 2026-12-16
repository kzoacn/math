import ECSolve.QuotientLinearProgram
import ECSolve.DegreeOrder
import ECSolve.ProjectProducts

/-!
# Encodings for squarefree terms and independent ordinate choices

Both a branch and a subset are encoded by the list of labels where the
indicator is true. The label order is fixed and supplied explicitly to
programs that have to construct such lists. Reading a single indicator
requires only a membership scan.
-/

namespace ECSolve.QuotientLinear

open TraceCRT.BinaryPT Project

class LayoutOrder (α : Type) where
  order : List α
  layout : Layout order

def labels (α : Type) [h : LayoutOrder α] : List α := h.order

theorem valid (α : Type) [h : LayoutOrder α] : Layout (labels α) := h.layout

variable {α : Type} [LayoutOrder α]

theorem mem_support (ε : α → Bool) (x : α) :
    x ∈ (labels α).filter ε ↔ ε x = true := by
  simp [List.mem_filter,(valid α).covers x]

theorem selected_set [DecidableEq α] (S : Finset α) :
    (select (labels α) S).toFinset = S := by
  ext x
  simp only [select,List.mem_toFinset,mem_support,decide_eq_true_eq]

theorem selected_length [DecidableEq α] (S : Finset α) :
    (select (labels α) S).length = S.card := by
  have hn : (select (labels α) S).Nodup := (valid α).nodup.filter _
  rw [← List.toFinset_card_of_nodup hn,selected_set]

theorem select_support [DecidableEq α] (ε : α → Bool) :
    select (labels α) ((labels α).filter ε).toFinset = (labels α).filter ε := by
  apply List.filter_congr
  intro x _
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq,List.mem_toFinset,mem_support]

variable [Pack α]

scoped instance : Pack (α → Bool) :=
  ⟨fun ε => encode ((labels α).filter ε)⟩

theorem encode_branch (ε : α → Bool) : encode ε = encode ((labels α).filter ε) := rfl

scoped instance [FaithfulPack α] : FaithfulPack (α → Bool) where
  inj := by
    intro ε δ h
    have he : (labels α).filter ε = (labels α).filter δ := encode_injective h
    funext x
    rw [Bool.eq_iff_iff,← mem_support,← mem_support δ,he]

variable [DecidableEq α]

scoped instance : Pack (Finset α) :=
  ⟨fun S => encode (select (labels α) S)⟩

theorem encode_subset (S : Finset α) : encode S = encode (select (labels α) S) := rfl

scoped instance [FaithfulPack α] : FaithfulPack (Finset α) where
  inj := by
    intro S T h
    have he : select (labels α) S = select (labels α) T := encode_injective h
    exact (selected_set S).symm.trans ((congrArg List.toFinset he).trans (selected_set T))

end ECSolve.QuotientLinear

namespace ECSolve.TraceCRT.BinaryPT

open ECSolve.QuotientLinear Project

variable {I : Type} {X : I → Tree} {A : I → Type}
    [∀ i, LayoutOrder (A i)] [∀ i, Pack (A i)]
    {ε : ∀ i, A i → Bool} {x : ∀ i, A i} {S : ∀ i, Finset (A i)}

theorem P.branchSupport (hε : P X ε) :
    P X (fun i => (labels (A i)).filter (ε i)) := hε

theorem Bounded.branch (hs : P X (fun i => labels (A i))) :
    Bounded X (fun i => A i → Bool) :=
  Bounded.of_small hs.width (fun _ _ => width_encode_sublist List.filter_sublist)

variable [∀ i, DecidableEq (A i)]

theorem P.selected (hS : P X S) :
    P X (fun i => select (labels (A i)) (S i)) := hS

theorem P.subsetCard (hS : P X S) :
    P X (fun i => (S i).card) :=
  hS.selected.length.congr (fun _ => selected_length _)

theorem Bounded.subset (hs : P X (fun i => labels (A i))) :
    Bounded X (fun i => Finset (A i)) :=
  Bounded.of_small hs.width (fun _ _ => width_encode_sublist List.filter_sublist)

variable [∀ i, FaithfulPack (A i)]

theorem P.branchApply (hε : P X ε) (hx : P X x) : P X (fun i => ε i (x i)) := by
  apply (hx.mem hε.branchSupport).congr
  intro i
  rw [Bool.eq_iff_iff,decide_eq_true_eq,mem_support]

theorem P.inSubset (hx : P X x) (hS : P X S) : P X (fun i => decide (x i ∈ S i)) := by
  apply (hx.mem hS.selected).congr
  intro i
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,select,mem_support,decide_eq_true_eq]

theorem P.updateBranch {b : I → Bool} (hs : P X (fun i => labels (A i)))
    (hε : P X ε) (hx : P X x) (hb : P X b) :
    P X (fun i => Function.update (ε i) (x i) (b i)) := by
  change P X (fun i => (labels (A i)).filter (Function.update (ε i) (x i) (b i)))
  apply hs.filter
  intro J Y σ h y _ hy
  apply ((hy.eq (hx.pull h)).ite (hb.pull h) ((hε.pull h).branchApply hy)).congr
  intro j
  exact (Function.update_apply _ _ _ _).symm

end ECSolve.TraceCRT.BinaryPT
