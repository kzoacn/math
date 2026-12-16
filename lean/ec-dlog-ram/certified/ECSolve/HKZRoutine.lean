import ECSolve.HKZController

/-!
# Uniform BinaryPT programs for exact measured HKZ reduction

For every family of valid encoded rational Gram matrices, a polynomial
bound on `(r+2)^(r+1)` suffices. The program returns both the unimodular
basis change and the exact count of recursive calls and enumeration nodes.
The encoded state widths are polynomial in rank and initial binary width.

The degree in the stated numerical parameter is not optimized by this
compilation. The measured count has its own explicit bound `HKZ.cost_le`.
-/

namespace ECSolve.HKZ.Program

open ECSolve.TraceCRT.BinaryPT ECSolve.Integral.Program
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid)

variable {I : Type} {X : I → Tree} {r : I → ℕ} {G : ∀ i, QMat (r i)}

theorem run_packed (hr : P X r) (hs : Small X (fun i => (r i+2)^(r i+1)))
    (hg : P X G) (hv : ∀ i, Valid (G i)) :
    P X (fun i => ECSolve.HKZ.run (r i) (G i)) := by
  have hd := ECSolve.Det.small_rank hs
  have hlen : P X (fun i => 2*Machine.budget (r i)) :=
    (P.const X 2).nmul (((hr.nadd (P.const X 2)).npow hr.succ hd.succ).npow_const 6)
  have hsize : Small X (fun i => 2*Machine.budget (r i)) :=
    (Small.const X 2).mul (hs.pow 6)
  have h0 := Machine.enter_program hr hg (P.const X (.num 1 : Tree))
  have h := Machine.walk_program Machine.step_program hs (Machine.room_small hd hg) hlen
    hsize h0 (fun i => Machine.execution (hv i)) (fun _ => .idle _)
  have hu : P X (fun i => ECSolve.HKZ.reduce (r i) (G i)) := h.fst.right
  exact hu.pair h.snd

theorem run (hr : P X r) (hs : Small X (fun i => (r i+2)^(r i+1)))
    (hg : PF₂ X (fun i a b => G i a b)) (hv : ∀ i, Valid (G i)) :
    P X (fun i => ECSolve.HKZ.run (r i) (G i)) :=
  let hd := ECSolve.Det.small_rank hs
  run_packed hr hs (fin_matrix hr hd hr hd hg) hv

theorem reduce (hr : P X r) (hs : Small X (fun i => (r i+2)^(r i+1)))
    (hg : PF₂ X (fun i a b => G i a b)) (hv : ∀ i, Valid (G i)) :
    PF₂ X (fun i a b => ECSolve.HKZ.reduce (r i) (G i) a b) :=
  fin_matrix_entries (run hr hs hg hv).fst

theorem cost (hr : P X r) (hs : Small X (fun i => (r i+2)^(r i+1)))
    (hg : PF₂ X (fun i a b => G i a b)) (hv : ∀ i, Valid (G i)) :
    P X (fun i => ECSolve.HKZ.cost (r i) (G i)) :=
  (run hr hs hg hv).snd

end ECSolve.HKZ.Program
