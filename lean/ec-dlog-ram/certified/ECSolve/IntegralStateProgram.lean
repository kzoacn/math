import ECSolve.IntegralGaussPack

/-!
# Binary rational state updates

All vector and matrix operations are carried out on explicit dense
tables. Both the input and output of a move use the same rational state
code, including at the distinguished coordinate.
-/

namespace ECSolve.Integral.Program

open Matrix BinaryEC.Poisson ECSolve.Gauss ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT

variable {I : Type} {X : I → Tree} {d : I → ℕ}
    {M : ∀ i, RatMat (d i)} {T : ∀ i, Table (d i)} {H : ∀ i, ZMat (d i)}
    {x y : ∀ i, Ax (d i) → ℚ} {l : ∀ i, Ax (d i) → ℤ}
    {S : ∀ i, Basis (d i)} {m : ∀ i, Move (d i)}
    {p p₀ : ∀ i, QPoint (d i)} {q : I → ℚ}

theorem axis_add (hd : P X d) (hs : Small X d) (hx : P X x) (hy : P X y) :
    P X (fun i => x i + y i) := by
  refine axis_vec hd hs ?_
  intro J Y σ he a ha
  exact (axis_entries hx he ha).qadd (axis_entries hy he ha)

theorem axis_sub (hd : P X d) (hs : Small X d) (hx : P X x) (hy : P X y) :
    P X (fun i => x i - y i) := by
  refine axis_vec hd hs ?_
  intro J Y σ he a ha
  exact (axis_entries hx he ha).qsub (axis_entries hy he ha)

theorem axis_dot (hd : P X d) (hs : Small X d) (hx : P X x) (hy : P X y) :
    P X (fun i => x i ⬝ᵥ y i) := by
  unfold dotProduct
  refine axis_sum hd hs ?_
  intro J Y σ he a ha
  exact (axis_entries hx he ha).qmul (axis_entries hy he ha)

theorem axis_mulVec (hd : P X d) (hs : Small X d) (hM : P X M) (hx : P X x) :
    P X (fun i => M i *ᵥ x i) := by
  refine axis_vec hd hs ?_
  intro J Y σ he a ha
  have hr : P Y (fun t => M (σ t) (a t)) :=
    axis_entry (v := fun t j k => M (σ t) j k) (hM.pull he) ha
  exact axis_dot (hd.pull he) (hs.pull he) hr (hx.pull he)

theorem axis_phase (hd : P X d) (hs : Small X d) (hM : P X M) (hw : P X y) (hx : P X x) :
    P X (fun i => phase (M i) (y i) (x i)) :=
  ((axis_dot hd hs hx (axis_mulVec hd hs hM hx)).qdiv (P.const X (2 : ℚ))).qadd
    (axis_dot hd hs hw hx)

theorem matrix_real (hd : P X d) (hs : Small X d) (hT : P X T) :
    P X (fun i => Table.real (T i)) := by
  refine axis_matrix hd hs ?_
  intro J Y σ he a b ha hb
  exact (axis_matrix_entries hT he ha hb).fst

theorem matrix_imag (hd : P X d) (hs : Small X d) (hT : P X T) :
    P X (fun i => Table.imag (T i)) := by
  refine axis_matrix hd hs ?_
  intro J Y σ he a b ha hb
  exact (axis_matrix_entries hT he ha hb).snd

theorem matrix_int (hd : P X d) (hs : Small X d) (hH : P X H) :
    P X (fun i => integerMat (H i)) := by
  refine axis_matrix hd hs ?_
  intro J Y σ he a b ha hb
  exact (axis_matrix_entries hH he ha hb).qint

theorem matrix_transpose {A : I → Type} [∀ i, Pack (A i)]
    {R : ∀ i, Matrix (Ax (d i)) (Ax (d i)) (A i)}
    (hd : P X d) (hs : Small X d) (hR : P X R) :
    P X (fun i => (R i)ᵀ) := by
  refine axis_matrix hd hs ?_
  intro J Y σ he a b ha hb
  exact axis_matrix_entries hR he hb ha

theorem point_start (hd : P X d) (hs : Small X d)
    (hT : P X T) (hl : P X y) (ha : P X x) :
    P X (fun i => QPoint.start (T i) (y i) (x i)) := by
  have hm := matrix_real hd hs hT
  simp only [QPoint.start, vec_eq]
  exact point_make ha (axis_add hd hs hl (axis_mulVec hd hs hm ha))
    (axis_phase hd hs hm hl ha)

theorem point_basis (hd : P X d) (hs : Small X d) (hS : P X S) (hp : P X p) :
    P X (fun i => QPoint.basis (S i) (p i)) := by
  have hu := matrix_int hd hs (basis_U hS)
  have hw := matrix_int hd hs (basis_W hS)
  simp only [QPoint.basis, vec_eq]
  exact point_make (axis_mulVec hd hs hw (point_a hp))
    (axis_mulVec hd hs (matrix_transpose hd hs hu) (point_w hp)) (point_phase hp)

theorem point_shift (hd : P X d) (hs : Small X d) (hH : P X H) (hp : P X p) :
    P X (fun i => QPoint.shift (H i) (p i)) := by
  have hm := matrix_int hd hs hH
  have ht := axis_mulVec hd hs hm (point_a hp)
  have hu : P X (fun i => (integerMat (H i)).diag) := by
    refine axis_vec hd hs ?_
    intro J Y σ he a ha
    exact axis_matrix_entries hm he ha ha
  have hv : P X (fun i => (2 : ℚ)⁻¹ • (integerMat (H i)).diag) := by
    refine axis_vec hd hs ?_
    intro J Y σ he a ha
    exact (P.const Y ((2 : ℚ)⁻¹)).qmul (axis_entries hu he ha)
  simp only [QPoint.shift, vec_eq]
  exact point_make (point_a hp) (axis_sub hd hs (axis_add hd hs (point_w hp) hv) ht)
    ((point_phase hp).qadd (((axis_dot hd hs hu (point_a hp)).qsub
      (axis_dot hd hs (point_a hp) ht)).qdiv (P.const X (2 : ℚ))))

theorem axis_head (X : I → Tree) (d : I → ℕ) :
    P X (fun i => (Sum.inl () : Ax (d i))) := (P.unit X).inl

theorem axis_replace_head (hd : P X d) (hs : Small X d) (hq : P X q) (hx : P X x) :
    P X (fun i => pair (q i) (fun k => x i (.inr k))) := by
  refine axis_vec hd hs ?_
  intro J Y σ he a ha
  apply ha.sumCases
  · intro L Z τ ht u hu _
    exact (hq.pull (he.trans ht)).congr fun t => by rw [hu t]; rfl
  · intro L Z τ ht u hu h
    exact (axis_entries hx (he.trans ht) h.inr).congr fun t => by rw [hu t]; rfl

theorem point_rotate (hd : P X d) (hs : Small X d) (hp : P X p) :
    P X (fun i => QPoint.rotate (p i)) := by
  have ha := axis_entry (point_a hp) (axis_head X d)
  have hw := axis_entry (point_w hp) (axis_head X d)
  simp only [QPoint.rotate, vec_eq]
  exact point_make (axis_replace_head hd hs hw (point_a hp))
    (axis_replace_head hd hs ha.qneg (point_w hp)) ((point_phase hp).qsub (ha.qmul hw))

theorem point_delta (hd : P X d) (hs : Small X d) (hp : P X p) (hl : P X l) :
    P X (fun i => QPoint.delta (p i) (l i)) := by
  refine axis_vec hd hs ?_
  intro J Y σ he a ha
  exact (axis_entries hl he ha).qint.qsub (axis_entries (point_a hp) he ha)

theorem point_angle (hd : P X d) (hs : Small X d)
    (hT : P X T) (hp : P X p) (hl : P X l) :
    P X (fun i => QPoint.angleAt (T i) (p i) (l i)) :=
  (point_phase hp).qadd (axis_phase hd hs (matrix_real hd hs hT) (point_w hp)
    (point_delta hd hs hp hl))

theorem point_ell (hd : P X d) (hs : Small X d)
    (hT : P X T) (hp : P X p) (hl : P X l) :
    P X (fun i => QPoint.ellAt (T i) (p i) (l i)) := by
  have hv := point_delta hd hs hp hl
  exact axis_dot hd hs hv (axis_mulVec hd hs (matrix_imag hd hs hT) hv)

theorem point_exponent (hd : P X d) (hs : Small X d)
    (hT : P X T) (h₀ : P X p₀) (hp : P X p) (hl : P X l) (hq : P X q) :
    P X (fun i => QPoint.exponentAt (T i) (p₀ i) (p i) (l i) (q i)) :=
  ((point_ell hd hs hT hp hl).qneg.qsub hq).pair ((P.const X (2 : ℚ)).qmul
    ((point_angle hd hs hT hp hl).qsub (point_angle hd hs hT h₀ hl)))

theorem move_apply (hd : P X d) (hs : Small X d) (hm : P X m) (hp : P X p) :
    P X (fun i => Move.apply (m i) (p i)) := by
  apply (move_code hm).optionCases
  · intro J Y σ hσ hn
    apply (point_rotate (hd.pull hσ) (hs.pull hσ) (hp.pull hσ)).congr
    intro t
    rw [← readMove_code (m _), hn t]
    rfl
  · intro J Y σ hσ v he hv
    apply hv.sumCases
    · intro L Z τ hτ S' hS h
      have ht := hσ.trans hτ
      apply (point_basis (hd.pull ht) (hs.pull ht) h (hp.pull ht)).congr
      intro t
      rw [← readMove_code (m _), he (τ t), hS t]
      rfl
    · intro L Z τ hτ H' hH h
      have ht := hσ.trans hτ
      apply (point_shift (hd.pull ht) (hs.pull ht) h (hp.pull ht)).congr
      intro t
      rw [← readMove_code (m _), he (τ t), hH t]
      rfl

end ECSolve.Integral.Program
