import ECSolve.QuotientLinearPack

/-!
# Programs for the recovery rows, columns and solve

The branch count and the precision are numerical size parameters.
The coordinate lists themselves and the matrix entries are obtained
by uniform programs. No table of all subsets is supplied.
-/

namespace ECSolve.QuotientLinear

open Project

variable {α : Type} [DecidableEq α]

def children (x : α) (es : List (α → Bool)) : List (α → Bool) :=
  es.flatMap fun ε => [Function.update ε x true,Function.update ε x false]

theorem branches_fold (s : List α) :
    s.foldr children [fun _ => false] = branches s := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [List.foldr_cons,ih,branches]; rfl

end ECSolve.QuotientLinear

namespace ECSolve.TraceCRT.BinaryPT

open ECSolve.QuotientLinear ECSolve.Project ECSolve.Degree.System

variable {I : Type} {X : I → Tree} {A : I → Type}
    [∀ i, LayoutOrder (A i)] [∀ i, Pack (A i)] [∀ i, DecidableEq (A i)]
    {k : I → ℕ}

theorem P.termFits {a : ∀ i, Term (A i) (k i)} (ha : P X a) (hk : P X k) :
    P X (fun i => decide (fits (a i))) :=
  (ha.fst.finVal.nadd ((P.const X 2).nmul ha.snd.subsetCard)).nle hk

variable [∀ i, FaithfulPack (A i)]

theorem P.branchList (hs : P X (fun i => labels (A i)))
    (hsize : Small X (fun i => 2 ^ (labels (A i)).length)) :
    P X (fun i => branches (labels (A i))) := by
  have hz : P X (fun i => fun _ : A i => false) := by
    refine (P.nil (A := A)).of_encode ?_
    intro i
    rw [encode_branch,List.filter_eq_nil_iff.mpr (by simp)]
  refine (hs.foldr (f := fun _ => children) hz.singleton ?_ ?_).congr (fun i => branches_fold _)
  · intro J Y σ h x es hx hes
    unfold children
    apply hes.flatMap
    intro L Z τ g ε _ hε
    have hu := hs.pull (h.trans g)
    exact (hu.updateBranch hε (hx.pull g) (P.const Z true)).cons
      (hu.updateBranch hε (hx.pull g) (P.const Z false)).singleton
  · obtain ⟨d,hd⟩ := (Bounded.branch hs).list hsize
    refine ⟨d,fun i j _ => ?_⟩
    rw [branches_fold]
    have hl : (branches ((labels (A i)).drop j)).length ≤ 2 ^ (labels (A i)).length := by
      rw [branches_length,List.length_drop]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    exact hd i ⟨_,hl⟩

theorem P.subsetList (hs : P X (fun i => labels (A i)))
    (hsize : Small X (fun i => 2 ^ (labels (A i)).length)) :
    P X (fun i => subsets (labels (A i))) := by
  unfold subsets
  apply (hs.branchList hsize).map
  intro J Y σ _ ε _ hε
  apply hε.of_encode
  intro j
  rw [encode_branch,encode_subset,select_support]

theorem P.termList (hs : P X (fun i => labels (A i)))
    (hsize : Small X (fun i => 2 ^ (labels (A i)).length))
    (hk : P X k) (hks : Small X k) :
    P X (fun i => terms (labels (A i)) (k i)) :=
  (hk.succ.finRange hks.succ).product (hs.subsetList hsize)

theorem P.colList (hs : P X (fun i => labels (A i)))
    (hsize : Small X (fun i => 2 ^ (labels (A i)).length))
    (hk : P X k) (hks : Small X k) :
    P X (fun i => Degree.System.colList (labels (A i)) (k i)) :=
  (P.const X [true,false]).product (hs.termList hsize hk hks)

theorem P.rowList (hs : P X (fun i => labels (A i)))
    (hsize : Small X (fun i => 2 ^ (labels (A i)).length))
    (hk : P X k) (hks : Small X k) :
    P X (fun i => Degree.System.rowList (labels (A i)) (k i)) := by
  have hr := ((P.const X 2).nmul hk).succ.finRange ((Small.const X 2).mul hks).succ
  unfold Degree.System.rowList
  apply (P.unit X).inl.cons
  apply ((hs.branchList hsize).product hr).map
  intro J Y σ _ a _ ha
  exact ha.inr

variable {K : I → Type} [∀ i, Pack (K i)] [∀ i, Field (K i)]

omit [∀ i, FaithfulPack (A i)] [∀ i, DecidableEq (A i)] in
theorem PField.systemRhs (hK : PField X K) (A : I → Type)
    [∀ i, LayoutOrder (A i)] [∀ i, Pack (A i)] (k : I → ℕ) :
    PF X (fun i => (rhs : Row (A i) (k i) → K i)) := by
  intro J Y σ h r hr
  apply hr.sumCases
  · intro L Z τ g a he _
    exact (hK.one.pull (h.trans g)).congr fun j => by dsimp only; rw [he j,rhs]
  · intro L Z τ g a he _
    exact (hK.zero.pull (h.trans g)).congr fun j => by dsimp only; rw [he j,rhs]

variable [∀ i, DecidableEq (K i)] [∀ i, Fintype (A i)]
    {M : ∀ i, Row (A i) (k i) → Col (A i) (k i) → K i}

/-- A single program materializes the solution vector. -/
theorem PField.systemResult (hK : PField X K) (hs : P X (fun i => labels (A i)))
    (hsize : Small X (fun i => 2 ^ (labels (A i)).length))
    (hk : P X k) (hks : Small X k) (hM : PF₂ X M) :
    P X (fun i => result (M i) rhs (rowList (labels (A i)) (k i))
      (colList (labels (A i)) (k i))) :=
  hK.linearResult (M := M) (b := fun _ => rhs) hM (hK.systemRhs A k)
    (hs.rowList hsize hk hks) (hs.colList hsize hk hks) (fun i => col_mem (valid (A i)))

theorem PField.systemSolve (hK : PField X K) (hs : P X (fun i => labels (A i)))
    (hsize : Small X (fun i => 2 ^ (labels (A i)).length))
    (hk : P X k) (hks : Small X k) (hM : PF₂ X M) :
    PF X (fun i => solve (M i) rhs (rowList (labels (A i)) (k i))
      (colList (labels (A i)) (k i))) :=
  hK.readColumn (hK.systemResult hs hsize hk hks hM)

end ECSolve.TraceCRT.BinaryPT
