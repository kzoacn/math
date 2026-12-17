import ECSolve.HKZInstruction
import ECSolve.Shortest

/-!
# Returning from a recursive projection in BinaryPT

Only a successful comparison invokes the shortest-vector program.
Its node-count hypothesis follows on this branch from the projected
minimum conditions, the size-reduced coefficients and the comparison.
-/

namespace ECSolve.HKZ.Machine

open Matrix ECSolve.TraceCRT.BinaryPT
open ECSolve.Integral.Program
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.ReductionSpec (Tail pair)
open DLog.GramShortest (search)
open DLog.QuasiNodes (nodes)

variable {I : Type} {X : I → Tree} {r : I → ℕ} {s : I → Tree} {last : I → Bool}
    {G H : ∀ i, QMat (r i+3)} {U V : ∀ i, ZMat (r i+3)}
    {M : ∀ i, ZMat (r i+2)}

theorem test_program (hH : P X H) :
    P X (fun i => decide (3 * H i 0 0 ≤ 4 * H i 1 1)) := by
  have hz := Program.zero X (fun i => r i+2)
  have ho := Program.one X (fun i => r i+1)
  have hc := (P.const X (3:ℚ)).qmul (fin_matrix_entry hH hz hz)
  exact hc.qle ((P.const X (4:ℚ)).qmul (fin_matrix_entry hH ho ho))

theorem retry_program (hr : P X r) (hd : Small X r) (hg : P X G) (hv : P X V)
    (hs : P X s) (hH : P X H) (hvalid : ∀ i, Valid (H i)) :
    P X (fun i => dispatch false (G i) (V i * pair (H i)) (s i)) :=
  dispatch_program hr hd (P.const X false) hg
    (Program.imul hr.succ.succ.succ hd.succ.succ.succ hv
      (pair_program hr hd hH hvalid)) hs

theorem search_program (hr : P X r) (hd : Small X r) (hg : P X G) (hv : P X V)
    (hs : P X s) (hvalid : ∀ i, Valid (G i)) (hu : ∀ i, IsUnit (V i))
    (hH : P X H) (ht : ∀ i, Tail (H i))
    (hb : Small X (fun i => (r i+3+2)^(r i+3+1)))
    (ha : ∀ i, 3 * H i 0 0 ≤ 4 * H i 1 1) :
    P X (fun i => (finish (G i) (V i) (search (H i)) (s i), nodes (H i))) := by
  have hn : Small X (fun i => nodes (H i)) :=
    (hb.pow 6).mono fun i => budget_nodes (ht i) (ha i)
  have hm := ECSolve.Shortest.measured_packed hH (fun i => (ht i).valid) hn
  have hz : P X (fun i => search (H i)) := hm.fst.congr fun i => by
    rw [DLog.MeasuredShortest.search_eq]
  have hc : P X (fun i => nodes (H i)) := hm.snd.congr fun i => by
    rw [DLog.MeasuredShortest.search_eq]
  exact (finish_program hr hd hg hv hz hs hvalid hu).pair hc

theorem compared_program (hr : P X r) (hd : Small X r) (hg : P X G) (hv : P X V)
    (hs : P X s) (hvalid : ∀ i, Valid (G i)) (hu : ∀ i, IsUnit (V i))
    (ht : ∀ i, Tail (change (G i) (V i)))
    (hb : Small X (fun i => (r i+3+2)^(r i+3+1))) :
    P X (fun i => resume false (G i) (V i) (s i)) := by
  have hH := Program.rebase hr.succ.succ.succ hd.succ.succ.succ hg hv
  apply (test_program hH).boolCases
  · intro J Y σ hσ ha
    have h := search_program (hr.pull hσ) (hd.pull hσ) (hg.pull hσ) (hv.pull hσ)
      (hs.pull hσ) (fun j => hvalid (σ j)) (fun j => hu (σ j)) (hH.pull hσ)
      (fun j => ht (σ j)) (hb.pull hσ) (fun j => of_decide_eq_true (ha j))
    apply h.congr
    intro j
    simp only [resume, Bool.false_eq_true, ↓reduceIte, if_pos (of_decide_eq_true (ha j))]
  · intro J Y σ hσ ha
    have h := retry_program (hr.pull hσ) (hd.pull hσ) (hg.pull hσ) (hv.pull hσ)
      (hs.pull hσ) (hH.pull hσ) (fun j => (ht (σ j)).valid)
    apply (h.pair (P.const Y 0)).congr
    intro j
    simp only [resume, Bool.false_eq_true, ↓reduceIte, if_neg (of_decide_eq_false (ha j))]

theorem back_program (hr : P X r) (hd : Small X r) (hl : P X last) (hg : P X G)
    (hu : P X U) (hm : P X M) (hs : P X s) (hvalid : ∀ i, Valid (G i))
    (hx : ∀ i, IsUnit (U i)) (hy : ∀ i, IsUnit (M i))
    (hv : ∀ i, IsUnit (lift (G i) (U i) (M i)))
    (ht : ∀ i, Tail (change (G i) (lift (G i) (U i) (M i))))
    (hb : Small X (fun i => (r i+3+2)^(r i+3+1))) :
    P X (fun i => resume (last i) (G i) (lift (G i) (U i) (M i)) (s i)) := by
  have hp := lift_program hr hd hg hu hm hvalid hx hy
  have hf := (leave_program hp hs).pair (P.const X 0)
  have hc := compared_program hr hd hg hp hs hvalid hv ht hb
  exact (hl.bite hf hc).congr fun i => by cases last i <;> simp [resume]

end ECSolve.HKZ.Machine
