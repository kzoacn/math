import ECSolve.GaussTraceCode
import ECSolve.DetPolyHKZ

/-! # Uniform binary programs for each period update -/

namespace ECSolve.Gauss.Program
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open ECSolve.Integral.Program (axis_matrix axis_matrix_entry axis_matrix_entries fin_matrix
  fin_matrix_entries basis_U basis_make move_basis move_shift move_rotate matrix_int
  matrix_transpose matrix_real matrix_imag axis_sum head_value head_index)
open BinaryEC.ThetaBox (headEquiv)
open Matrix

variable {I : Type} {X : I → Tree} {d : I → ℕ} {T : ∀ i, Table (d i)}
  {t : ∀ i, Trace (d i)} {S : ∀ i, Basis (d i)}
  {M N : ∀ i, RatMat (d i)} {U : ∀ i, ZMat (d i)}

theorem order_at {a : ∀ i, Fin (Fintype.card (Ax (d i)))} (ha : P X a) :
    P X (fun i => order (d i) (a i)) :=
  head_value (v:=fun i => finCongr axes_card (a i)) (ha.of_encode fun _ => rfl)

theorem index_at {a : ∀ i, Ax (d i)} (ha : P X a) :
    P X (fun i => (order (d i)).symm (a i)) :=
  (head_index ha).of_encode fun _ => rfl

theorem reorder_program (hd : P X d) (hs : Small X d) (hM : P X M) :
    P X (fun i => reorder (M i)) := by
  refine fin_matrix (axis_count hd) (axis_small hs) (axis_count hd) (axis_small hs) ?_
  intro J Y σ he a b ha hb
  exact axis_matrix_entries hM he (order_at ha) (order_at hb)

theorem restore_program (hd : P X d) (hs : Small X d)
    {A : ∀ i, Matrix (Fin (Fintype.card (Ax (d i)))) (Fin (Fintype.card (Ax (d i)))) ℤ}
    (hA : P X A) : P X (fun i => restore (A i)) := by
  refine axis_matrix hd hs ?_
  intro J Y σ he a b ha hb
  exact fin_matrix_entries hA he (index_at ha) (index_at hb)

theorem basis_program (hd : P X d) (hs : Small X d)
    {A : ∀ i, Matrix (Fin (Fintype.card (Ax (d i)))) (Fin (Fintype.card (Ax (d i)))) ℤ}
    (hA : P X A) :
    P X (fun i => Basis.mk (restore (A i)) (restore (HKZ.inverse (A i)))) :=
  basis_make (restore_program hd hs hA) (restore_program hd hs (ECSolve.Det.hinv_packed hA))

theorem matrix_product (hd : P X d) (hs : Small X d) (hM : P X M) (hN : P X N) :
    P X (fun i => M i * N i) := by
  refine axis_matrix hd hs ?_
  intro J Y σ he a b ha hb
  simp only [Matrix.mul_apply]
  refine axis_sum (hd.pull he) (hs.pull he) ?_
  intro L Z τ ht j hj
  exact (axis_matrix_entries hM (he.trans ht) (ha.pull ht) hj).qmul
    (axis_matrix_entries hN (he.trans ht) hj (hb.pull ht))

theorem change_program (hd : P X d) (hs : Small X d) (hU : P X U) (hM : P X M) :
    P X (fun i => Table.change (U i) (M i)) := by
  have hv := matrix_int hd hs hU
  simp only [Table.change,tab_eq]
  exact matrix_product hd hs (matrix_product hd hs (matrix_transpose hd hs hv) hM) hv

theorem basis_table (hd : P X d) (hs : Small X d) (hU : P X U) (hT : P X T) :
    P X (fun i => Table.basis (U i) (T i)) := by
  have hr := change_program hd hs hU (matrix_real hd hs hT)
  have hi := change_program hd hs hU (matrix_imag hd hs hT)
  simp only [Table.basis,tab_eq]
  refine axis_matrix hd hs ?_
  intro J Y σ he a b ha hb
  exact (axis_matrix_entries hr he ha hb).pair (axis_matrix_entries hi he ha hb)

theorem basis_trace (hd : P X d) (hs : Small X d) (ht : P X t) (hS : P X S) :
    P X (fun i => (t i).basis (S i)) :=
  make_trace (basis_table hd hs (basis_U hS) (trace_table ht))
    ((move_basis hS).cons (trace_path ht)) (trace_poles ht)

theorem round_program {y : I → ℚ} (hy : P X y) : P X (fun i => round (y i)) :=
  (hy.qadd (P.const X (1/2:ℚ))).qfloor.congr fun _ => (round_eq _).symm

theorem translation_program (hd : P X d) (hs : Small X d) (hT : P X T) :
    P X (fun i => Table.translation (T i)) := by
  simp only [Table.translation,tab_eq]
  refine axis_matrix hd hs ?_
  intro J Y σ he a b ha hb
  exact round_program (axis_matrix_entries hT he ha hb).fst

theorem shift_table (hd : P X d) (hs : Small X d) (hT : P X T) (hU : P X U) :
    P X (fun i => Table.shift (T i) (U i)) := by
  simp only [Table.shift,tab_eq]
  refine axis_matrix hd hs ?_
  intro J Y σ he a b ha hb
  exact sub (axis_matrix_entries hT he ha hb)
    ((axis_matrix_entries hU he ha hb).qint.pair (P.const Y (0:ℚ)))

theorem shift_trace (hd : P X d) (hs : Small X d) (ht : P X t) :
    P X (fun i => (t i).shift) := by
  have hT := trace_table ht
  have hu := translation_program hd hs hT
  exact make_trace (shift_table hd hs hT hu) ((move_shift hu).cons (trace_path ht)) (trace_poles ht)

theorem first_axis (X : I → Tree) (d : I → ℕ) :
    P X (fun i => (Sum.inl () : Ax (d i))) := (P.unit X).inl

theorem head_program (hT : P X T) : P X (fun i => Table.head (T i)) :=
  axis_matrix_entry hT (first_axis X d) (first_axis X d)

theorem tail_program (hT : P X T) {a : ∀ i, Fin (d i)} (ha : P X a) :
    P X (fun i => Table.tail (T i) (a i)) :=
  axis_matrix_entry hT ha.inr (first_axis X d)

theorem rotate_table (hd : P X d) (hs : Small X d) (hT : P X T) :
    P X (fun i => Table.rotate (T i)) := by
  have ht := head_program hT
  simp only [Table.rotate,tab_eq]
  refine axis_matrix hd hs ?_
  intro J Y σ he a b ha hb
  apply ha.sumCases
  · intro L Z τ hu u hea _
    apply (hb.pull hu).sumCases
    · intro W V ρ hw w heb _
      apply (quotient (P.const V ((-1,0):Cq)) (ht.pull (he.trans (hu.trans hw)))).congr
      intro j
      rw [hea,heb]
      rfl
    · intro W V ρ hw w heb hp
      have hz := he.trans (hu.trans hw)
      apply (quotient (tail_program (hT.pull hz) hp) (ht.pull hz)).congr
      intro j
      rw [hea,heb]
      rfl
  · intro L Z τ hu u hea hv
    apply (hb.pull hu).sumCases
    · intro W V ρ hw w heb _
      have hz := he.trans (hu.trans hw)
      apply (quotient (tail_program (hT.pull hz) (hv.pull hw)) (ht.pull hz)).congr
      intro j
      rw [hea,heb]
      rfl
    · intro W V ρ hw w heb hp
      have hz := he.trans (hu.trans hw)
      have hm := axis_matrix_entries hT hz (hv.pull hw).inr hp.inr
      have hr := prod (tail_program (hT.pull hz) (hv.pull hw)) (tail_program (hT.pull hz) hp)
      apply (sub hm (quotient hr (ht.pull hz))).congr
      intro j
      rw [hea,heb]
      rfl

theorem rotate_trace (hd : P X d) (hs : Small X d) (ht : P X t) :
    P X (fun i => (t i).rotate) :=
  make_trace (rotate_table hd hs (trace_table ht))
    ((move_rotate X d).cons (trace_path ht)) ((head_program (trace_table ht)).cons (trace_poles ht))

theorem stop_program (ht : P X t) :
    P X (fun i => decide (1/2 ≤ (Table.head (t i).table).2)) :=
  (P.const X (1/2:ℚ)).qle (head_program (trace_table ht)).snd

end ECSolve.Gauss.Program
