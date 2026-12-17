import ECSolve.ColumnsBitsLadder
import ECSolve.ColumnsPayload

/-!
# Binary programs for the trial table

Each vector is represented by a list in index order. The two parts of
a column table are encoded separately. Signed index arithmetic uses the
two coefficients, so evaluation of a column requires no curve group input.
-/

namespace ECSolve.Columns.Bits
open ECSolve.TraceCRT.BinaryPT ECIdentity.Digits

scoped instance packTable {α : Type} [Pack α] {d : ℕ} : Pack (Table α d) :=
  ⟨fun t => encode (t.left,t.right)⟩

scoped instance packEntry {K : Type} [Pack K] : Pack (Entry K) :=
  ⟨fun v => encode (v.w,v.x,v.y)⟩

abbrev Two := Fin 2 → ℤ

scoped instance packTwo : Pack Two := ⟨fun v => encode (v 1,v 0)⟩

variable {I : Type} {X : I → Tree} {d B : I → ℕ}

section Bounds

theorem leftSize (hd : P X d) : P X (fun i => 2*d i - 1) :=
  ((P.const X 2).nmul hd).nsub (P.const X 1)

theorem leftSmall (hs : Small X d) : Small X (fun i => 2*d i - 1) :=
  ((Small.const X 2).mul hs).sub _

theorem trialSize (hd : P X d) : P X (fun i => 6*d i + 3) :=
  ((P.const X 6).nmul hd).nadd (P.const X 3)

theorem trialSmall (hs : Small X d) : Small X (fun i => 6*d i + 3) :=
  ((Small.const X 6).mul hs).add (Small.const X 3)

theorem col_bound (hd : P X d) : Bounded X (fun i => Col (d i)) :=
  (Bounded.fin (leftSize hd)).sum (Bounded.fin hd)

theorem trial_bound (hd : P X d) : Bounded X (fun i => Trial (d i)) :=
  Bounded.fin (trialSize hd)

variable {α : I → Type} [∀ i, Pack (α i)]

theorem colTable_bound (hs : Small X d) (h : Bounded X α) :
    Bounded X (fun i => Table (α i) (d i)) := by
  obtain ⟨k,hk⟩ := (vector_bound h (leftSmall hs)).prod (vector_bound h hs)
  exact ⟨k,fun i a => hk i (a.left,a.right)⟩

theorem colTable {f : ∀ i, Col (d i) → α i} (hd : P X d) (hs : Small X d) (hf : PF X f) :
    P X (fun i => Table.ofFn (f i)) := by
  have hl : P X (fun i => Vector.ofFn (fun j : Fin (2*d i-1) => f i (.inl j))) := by
    apply vector (leftSize hd) (leftSmall hs)
    intro J Y σ h j hj
    exact hf h (hj.inl (B := fun t => Fin (d (σ t))))
  have hr : P X (fun i => Vector.ofFn (fun j : Fin (d i) => f i (.inr j))) := by
    apply vector hd hs
    intro J Y σ h j hj
    exact hf h (hj.inr (A := fun t => Fin (2*d (σ t)-1)))
  exact hl.pair hr

theorem colRead {t : ∀ i, Table (α i) (d i)} {j : ∀ i, Col (d i)}
    (ht : P X t) (hj : P X j) : P X (fun i => (t i).read (j i)) := by
  have hp : P X (fun i => ((t i).left,(t i).right)) := ht
  apply hj.sumCases
  · intro J Y σ h a he ha
    exact (vector_read (hp.fst.pull h) ha).congr fun i => by rw [he i]; rfl
  · intro J Y σ h a he ha
    exact (vector_read (hp.snd.pull h) ha).congr fun i => by rw [he i]; rfl

end Bounds

section Lattice

variable {v w : I → Two} {n : I → ℕ}

theorem two_add (hv : P X v) (hw : P X w) : P X (fun i => v i + w i) := by
  have hv' : P X (fun i => (v i 1,v i 0)) := hv
  have hw' : P X (fun i => (w i 1,w i 0)) := hw
  exact (hv'.fst.iadd hw'.fst).pair (hv'.snd.iadd hw'.snd)

theorem two_sub (hv : P X v) (hw : P X w) : P X (fun i => v i - w i) := by
  have hv' : P X (fun i => (v i 1,v i 0)) := hv
  have hw' : P X (fun i => (w i 1,w i 0)) := hw
  exact (hv'.fst.isub hw'.fst).pair (hv'.snd.isub hw'.snd)

theorem two_smul (hn : P X n) (hv : P X v) : P X (fun i => n i • v i) := by
  have hv' : P X (fun i => (v i 1,v i 0)) := hv
  change P X (fun i => ((n i • v i) 1,(n i • v i) 0))
  simp only [Pi.smul_apply, nsmul_eq_mul]
  exact (hn.intCast.imul hv'.fst).pair (hn.intCast.imul hv'.snd)

theorem first_col (hd : ∀ i, 0 < d i) : P X (fun i => first (hd i)) :=
  ((P.const X (0 : ℕ)).finMk (fun i => by have := hd i; omega : ∀ i, 0 < 2*d i-1)).inl

theorem column {j : ∀ i, Col (d i)} (hB : P X B) (hs : Small X d)
    (hv : P X v) (hw : P X w) (hj : P X j) :
    P X (fun i => columns (B i) (d i) (v i) (w i) (j i)) := by
  apply hj.sumCases
  · intro J Y σ h a he ha
    have hl := ((leftSmall hs).pull h).mono (g := fun i => (a i).val) (fun i => (a i).isLt.le)
    exact (two_smul ((hB.pull h).npow ha.finVal hl) (hv.pull h)).congr fun i => by
      rw [he i]
      rfl
  · intro J Y σ h a he ha
    have hl := (hs.pull h).mono (g := fun i => (a i).val) (fun i => (a i).isLt.le)
    exact (two_smul ((hB.pull h).npow ha.finVal hl) (hw.pull h)).congr fun i => by
      rw [he i]
      rfl

end Lattice

section Candidate

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)] {a : ∀ i, K i}
    {W : ∀ i, Two → K i} {e v : I → Two} {T : ∀ i, Col (d i) → Two} {r : ∀ i, Col (d i)}

theorem entry (hK : PField X K) (hW : PF X W) (he : P X e) (ha : P X a) (hv : P X v) :
    P X (fun i => Columns.entry (W i) (e i) (a i) (v i)) := by
  have hz := hW.apply hv
  have hp := hW.apply (two_add hv he)
  have hm := hW.apply (two_sub hv he)
  have hq := hW.apply (two_add (two_add hv he) he)
  have hz₂ := hK.mul hz hz
  have hx := hK.div (hK.neg (hK.mul hp hm)) hz₂
  have hy := hK.div (hK.mul hq (hK.mul hm hm)) (hK.mul ha (hK.mul hz₂ hz))
  exact hz.pair (hx.pair hy)

theorem trials (hK : PField X K) (hW : PF X W) (he : P X e) (ha : P X a)
    (hd : P X d) (hs : Small X d) (hT : PF X T) (hr : P X r) :
    P X (fun i => Columns.trials (W i) (e i) (a i) (T i) (r i)) := by
  unfold Columns.trials
  apply colTable hd hs
  intro J Y σ h i hi
  apply vector ((trialSize hd).pull h) ((trialSmall hs).pull h)
  intro L Z τ g k hk
  have ht := h.trans g
  apply entry (hK.pull ht) (hW.pull ht) (he.pull ht) (ha.pull ht)
  exact two_add ((hT h hi).pull g) (two_smul hk.finVal ((hT.apply hr).pull ht))

omit [∀ i, Field (K i)] in
theorem cell {a : ∀ i, Trials (K i) (d i)} {j : ∀ i, Col (d i)} {k : ∀ i, Trial (d i)}
    (ha : P X a) (hj : P X j) (hk : P X k) :
    P X (fun i => cells (a i) (j i) (k i)) :=
  vector_read (colRead ha hj) hk

end Candidate
end ECSolve.Columns.Bits
