import ECSolve.DetIteration

/-!
# Binary computation of the elimination trajectory

The only unbounded searches in one elimination step are scans over the
remaining rows and tabulations over the remaining square. The state
width bound supports a single uniform program for the entire loop.
-/

namespace ECSolve.Det.Eliminate

open Integral TraceCRT.BinaryPT

variable {I : Type} {X : I → Tree} {r : I → ℕ}

private theorem zeroFin (X : I → Tree) (r : I → ℕ) :
    P X (fun i => (0 : Fin (r i+1))) := P.const X (0 : ℕ)

private theorem succFin {a : ∀ i, Fin (r i)} (ha : P X a) :
    P X (fun i => (a i).succ) := ha.finVal.succ

theorem swap_program {p a : ∀ i, Fin (r i+1)} (hp : P X p) (ha : P X a) :
    P X (fun i => Equiv.swap 0 (p i) (a i)) := by
  simp only [Equiv.swap_apply_def]
  have hz := zeroFin X r
  exact (ha.eq hz).ite hp ((ha.eq hp).ite hz ha)

theorem pivot_program {M : ∀ i, Square (r i+1)} (hr : P X r) (hs : Small X r)
    (hM : P X M) : P X (fun i => pivot (M i)) := by
  unfold pivot
  refine (hr.succ.finRange hs.succ).find? ?_
  intro J Y σ he a _ ha
  have h := Program.fin_matrix_entry (hM.pull he) ha (zeroFin Y (fun j => r (σ j)))
  exact (h.eq (P.const Y (0 : ℚ))).bnot

theorem permute_program {M : ∀ i, Square (r i+1)} (hr : P X r) (hs : Small X r)
    (hM : P X M) {p : ∀ i, Fin (r i+1)} (hp : P X p) :
    P X (fun i => permute (M i) (p i)) := by
  refine Program.fin_matrix hr.succ hs.succ hr.succ hs.succ ?_
  intro J Y σ he a b ha hb
  exact Program.fin_matrix_entry (hM.pull he) (swap_program (hp.pull he) ha) hb

theorem schur_program {M : ∀ i, Square (r i+1)} (hr : P X r) (hs : Small X r)
    (hM : P X M) : P X (fun i => schur (M i)) := by
  refine Program.fin_matrix hr hs hr hs ?_
  intro J Y σ he a b ha hb
  have hz := zeroFin Y (fun j => r (σ j))
  have h := hM.pull he
  have h₁ := Program.fin_matrix_entry h (succFin ha) (succFin hb)
  have h₂ := Program.fin_matrix_entry h (succFin ha) hz
  have h₃ := Program.fin_matrix_entry h hz hz
  have h₄ := Program.fin_matrix_entry h hz (succFin hb)
  exact h₁.qsub ((h₂.qdiv h₃).qmul h₄)

theorem take_program {s : ∀ i, State (r i+1)} (hr : P X r) (hs : Small X r)
    (hc : P X s) {p : ∀ i, Fin (r i+1)} (hp : P X p) :
    P X (fun i => takePivot (s i) (p i)) := by
  have hM := permute_program hr hs hc.snd hp
  have hz := zeroFin X r
  have ht := hc.fst.qmul (Program.fin_matrix_entry hM hz hz)
  exact ((hp.eq hz).ite ht ht.qneg).pair (schur_program hr hs hM)

theorem reduce_program {s : ∀ i, State (r i+1)} (hr : P X r) (hs : Small X r)
    (hc : P X s) : P X (fun i => reduce (s i)) := by
  have hz : P X (fun i => (0 : Square (r i))) := by
    refine Program.fin_matrix hr hs hr hs ?_
    intro J Y σ he a b ha hb
    exact P.const Y (0 : ℚ)
  unfold reduce
  refine (pivot_program hr hs hc.snd).optionElim ((P.const X (0 : ℚ)).pair hz) ?_
  intro J Y σ he p hp
  exact take_program (hr.pull he) (hs.pull he) (hc.pull he) hp

private theorem step_eq_program {k : I → ℕ} (he : r = fun i => k i + 1)
    (hk : P X k) (hs : Small X k) {s : ∀ i, State (r i)} (hc : P X s) :
    P X (fun i => step (s i)) := by
  subst r
  exact reduce_program hk hs hc

theorem step_program {s : ∀ i, State (r i)} (hr : P X r) (hs : Small X r)
    (hp : ∀ i, 0 < r i) (hc : P X s) : P X (fun i => step (s i)) :=
  step_eq_program (funext fun i => (Nat.succ_pred_eq_of_pos (hp i)).symm) hr.pred hs.pred hc

theorem states_program {M : ∀ i, Square (r i)} (hr : P X r) (hs : Small X r)
    (hM : P X M) : P X (fun i => states (M i) (r i)) := by
  refine hr.loop hs (fun i j => states (M i) j) ?_ ?_ ?_
  · obtain ⟨k,hk⟩ := stateWidth_small hs (detBits_small hs hM.width)
    exact ⟨k, fun i j _ => (states_width (M i) j).trans (hk i)⟩
  · exact (P.const X (1 : ℚ)).pair hM
  · intro J Y σ he j hj hp hc
    have hn : P Y (fun t => dimension (r (σ t)) (j t)) :=
      ((hr.pull he).nsub hp).congr fun _ => (dimension_eq _ _).symm
    have hb : Small Y (fun t => dimension (r (σ t)) (j t)) :=
      ((hs.pull he).sub j).congr fun _ => (dimension_eq _ _).symm
    exact step_program hn hb (fun t => by rw [dimension_eq]; exact Nat.sub_pos_of_lt (hj t)) hc

theorem evaluate_program {M : ∀ i, Square (r i)} (hr : P X r) (hs : Small X r)
    (hM : P X M) : P X (fun i => evaluate (M i)) :=
  (states_program hr hs hM).fst

end ECSolve.Det.Eliminate
