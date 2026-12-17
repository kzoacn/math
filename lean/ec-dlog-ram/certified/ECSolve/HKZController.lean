import ECSolve.HKZResume

/-!
# One fixed program for the reduction controller

A return with a caller has a pair in the left component. An invocation
has the leaf zero there. A return without a caller has the leaf one and
is held fixed. The program uses only the tags and the encoded registers.
Validity of the data is a hypothesis in the proofs of the branch costs.
-/

namespace ECSolve.HKZ.Machine

open ECSolve.TraceCRT.BinaryPT
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.ReductionSpec (Tail)

section Decode

@[local simp] private theorem pair_left (x y : Tree) : (Tree.pair x y).left = x := rfl
@[local simp] private theorem pair_right (x y : Tree) : (Tree.pair x y).right = y := rfl
@[local simp] private theorem pair_true (x y : Tree) : (Tree.pair x y).isPair = true := rfl

variable {N c : ℕ} {x y : Tree}

theorem back_view (he : Edge N x y c) (hf : x.left.isPair = true) :
    ∃ (n : ℕ) (last : Bool) (G : QMat (n+3)) (U : ZMat (n+3)) (M : ZMat (n+2)) (s : Tree),
      x = leave M (frame last G U s) ∧ (y,c) = resume last G (lift G U M) s ∧
      n+3 ≤ N ∧ Valid G ∧ IsUnit U ∧ IsUnit M ∧ IsUnit (lift G U M) ∧
        Tail (change G (lift G U M)) := by
  cases he with
  | @back n last G U M s hn hg hx hm hu ht =>
    exact ⟨n,last,G,U,M,s,rfl,rfl,hn,hg,hx,hm,hu,ht⟩
  | _ => contradiction

theorem idle_view (he : Edge N x y c) (hf : x.left.isPair = false) (ht : x.left ≠ .num 0) :
    (y,c) = (x,0) := by
  cases he with
  | idle => rfl
  | _ => simp [enter,leave,frame] at hf ht

theorem zero_view (he : Edge N x y c) (ht : x.left = .num 0) (hz : x.right.left = .num 0) :
    (y,c) = (leave (1 : ZMat 0) x.right.right.right, 1) := by
  cases he with
  | zero => rfl
  | _ => simp [enter,leave,frame] at ht hz

theorem one_view (he : Edge N x y c) (ht : x.left = .num 0) (ho : x.right.left = .num 1) :
    (y,c) = (leave (1 : ZMat 1) x.right.right.right, 1) := by
  cases he with
  | one => rfl
  | _ => simp [enter,leave,frame] at ht ho

theorem two_view (he : Edge N x y c) (ht : x.left = .num 0) (hw : x.right.left = .num 2) :
    ∃ G : QMat 2, Valid G ∧ x.right.right.left = encode G ∧
      (y,c) = (leave (DLog.RationalLLL.gauss G) x.right.right.right, 1) := by
  cases he with
  | @two G s hg => exact ⟨G,hg,rfl,rfl⟩
  | _ => simp [enter,leave,frame] at ht hw

theorem start_view (he : Edge N x y c) (ht : x.left = .num 0) (hz : x.right.left ≠ .num 0)
    (ho : x.right.left ≠ .num 1) (hw : x.right.left ≠ .num 2) :
    ∃ (n : ℕ) (G : QMat (n+3)), n+3 ≤ N ∧ Valid G ∧ x.right.left = .num (n+3) ∧
      x.right.right.left = encode G ∧
      (y,c) = (dispatch false G (DLog.RationalLLL.lll G) x.right.right.right, 1) := by
  cases he with
  | @start n G s hn hg => exact ⟨n,G,hn,hg,rfl,rfl,rfl⟩
  | _ => simp [enter,leave,frame] at ht hz ho hw

end Decode

section Compute

variable {I : Type} {X : I → Tree} {r c : I → ℕ} {x y : I → Tree}

theorem back_case (hr : Small X (fun i => (r i+2)^(r i+1))) (hx : P X x)
    (he : ∀ i, Edge (r i) (x i) (y i) (c i)) (hf : ∀ i, (x i).left.isPair = true) :
    P X (fun i => (y i, c i)) := by
  choose n last G U M s hin hout hn hv hu hm hunit ht using fun i => back_view (he i) (hf i)
  have ha := hx.congr hin
  have hlast : P X last := ha.left.left
  have hdim : P X n := ha.left.right.left
  have hg : P X G := ha.left.right.right.left
  have hU : P X U := ha.left.right.right.right.left
  have hs : P X s := ha.left.right.right.right.right
  have hM : P X M := ha.right
  have hd : Small X n := (ECSolve.Det.small_rank hr).mono fun i => (Nat.le_add_right _ _).trans (hn i)
  have hb := Program.growth_mono (s := fun i => n i+3) hr hn
  exact (back_program hdim hd hlast hg hU hM hs hv hu hm hunit ht hb).congr
    (fun i => (hout i).symm)

theorem start_case (hx : P X x)
    (he : ∀ i, Edge (r i) (x i) (y i) (c i)) (ht : ∀ i, (x i).left = .num 0)
    (hz : ∀ i, (x i).right.left ≠ .num 0) (ho : ∀ i, (x i).right.left ≠ .num 1)
    (hw : ∀ i, (x i).right.left ≠ .num 2) : P X (fun i => (y i,c i)) := by
  choose n G _hn hv hn' hg' hout using fun i => start_view (he i) (ht i) (hz i) (ho i) (hw i)
  have hdim : P X (fun i => n i+3) := hx.right.left.congr hn'
  have hg : P X G := hx.right.right.left.congr hg'
  have hd : Small X (fun i => n i+3) := (ECSolve.Det.packed_rank hg).2
  have hs := hx.right.right.right
  have hl := Program.lll hdim hd hg hv
  have h := dispatch_program hdim.pred.pred.pred hd.pred.pred.pred (P.const X false) hg hl hs
  exact (h.pair (P.const X 1)).congr (fun i => (hout i).symm)

theorem two_case (hx : P X x) (he : ∀ i, Edge (r i) (x i) (y i) (c i))
    (ht : ∀ i, (x i).left = .num 0) (hw : ∀ i, (x i).right.left = .num 2) :
    P X (fun i => (y i,c i)) := by
  choose G hv hg' hout using fun i => two_view (he i) (ht i) (hw i)
  have hg : P X G := hx.right.right.left.congr hg'
  have h := leave_program (Program.gauss hg hv) hx.right.right.right
  exact (h.pair (P.const X 1)).congr (fun i => (hout i).symm)

theorem large_case (hx : P X x)
    (he : ∀ i, Edge (r i) (x i) (y i) (c i)) (ht : ∀ i, (x i).left = .num 0)
    (hz : ∀ i, (x i).right.left ≠ .num 0) (ho : ∀ i, (x i).right.left ≠ .num 1) :
    P X (fun i => (y i,c i)) := by
  apply (hx.right.left.eq (P.const X (.num 2 : Tree))).boolCases
  · intro J Y σ hσ h
    exact two_case (hx.pull hσ) (fun i => he (σ i)) (fun i => ht (σ i))
      (fun i => of_decide_eq_true (h i))
  · intro J Y σ hσ h
    exact start_case (hx.pull hσ) (fun i => he (σ i)) (fun i => ht (σ i))
      (fun i => hz (σ i)) (fun i => ho (σ i)) (fun i => of_decide_eq_false (h i))

theorem positive_case (hx : P X x)
    (he : ∀ i, Edge (r i) (x i) (y i) (c i)) (ht : ∀ i, (x i).left = .num 0)
    (hz : ∀ i, (x i).right.left ≠ .num 0) : P X (fun i => (y i,c i)) := by
  apply (hx.right.left.eq (P.const X (.num 1 : Tree))).boolCases
  · intro J Y σ hσ h
    have hret := leave_program (P.const Y (1:ZMat 1)) (hx.pull hσ).right.right.right
    exact (hret.pair (P.const Y 1)).congr fun i =>
      (one_view (he (σ i)) (ht (σ i)) (of_decide_eq_true (h i))).symm
  · intro J Y σ hσ h
    exact large_case (hx.pull hσ) (fun i => he (σ i)) (fun i => ht (σ i))
      (fun i => hz (σ i)) (fun i => of_decide_eq_false (h i))

theorem enter_case (hx : P X x)
    (he : ∀ i, Edge (r i) (x i) (y i) (c i)) (ht : ∀ i, (x i).left = .num 0) :
    P X (fun i => (y i,c i)) := by
  apply (hx.right.left.eq (P.const X (.num 0 : Tree))).boolCases
  · intro J Y σ hσ h
    have hret := leave_program (P.const Y (1:ZMat 0)) (hx.pull hσ).right.right.right
    exact (hret.pair (P.const Y 1)).congr fun i =>
      (zero_view (he (σ i)) (ht (σ i)) (of_decide_eq_true (h i))).symm
  · intro J Y σ hσ h
    exact positive_case (hx.pull hσ) (fun i => he (σ i)) (fun i => ht (σ i))
      (fun i => of_decide_eq_false (h i))

theorem leaf_case (hx : P X x)
    (he : ∀ i, Edge (r i) (x i) (y i) (c i)) (hf : ∀ i, (x i).left.isPair = false) :
    P X (fun i => (y i,c i)) := by
  apply (hx.left.eq (P.const X (.num 0 : Tree))).boolCases
  · intro J Y σ hσ h
    exact enter_case (hx.pull hσ) (fun i => he (σ i))
      (fun i => of_decide_eq_true (h i))
  · intro J Y σ hσ h
    exact ((hx.pull hσ).pair (P.const Y 0)).congr fun i =>
      (idle_view (he (σ i)) (hf (σ i)) (of_decide_eq_false (h i))).symm

theorem step_program : StepProgram := by
  intro I X r x y c hr hx he
  apply hx.left.isPair.boolCases
  · intro J Y σ hσ h
    exact back_case (hr.pull hσ) (hx.pull hσ) (fun i => he (σ i)) h
  · intro J Y σ hσ h
    exact leaf_case (hx.pull hσ) (fun i => he (σ i)) h

end Compute
end ECSolve.HKZ.Machine
