import ECSolve.ExpandRun
import ECSolve.TraceReadDensePT

/-!
# Bit programs for the actual dense scan and interpolation

The uniform bound on the width of each suffix fold uses the length
of the current basis row. There is no oracle for polynomial arithmetic
or for interpolation. The phase replies enter as a separately provided
uniform bit program.
-/

namespace ECSolve.Expand.Bits

open ECSolve.TraceCRT.BinaryPT ECSolve.Expand.Dense
open ECSolve.TraceRead (Run)

section Folds

variable {L : Type} [Field L]

theorem horner_fold (x : L) (p : List L) :
    p.foldr (fun a b => a + x*b) 0 = (horner x p).val := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [List.foldr_cons, ih, horner]

variable [DecidableEq L]

theorem row_fold (x : L) (ys : List L) :
    ys.foldr (fun y p => if y = x then p else (update x y p).val) [1] = (row x ys).val := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldr_cons, ih, row]
    split <;> rfl

theorem accumulate_fold (xs : List L) (f : L → Run L) (ys : List L) :
    ys.foldr (fun y p =>
      (TraceRead.Dense.add (TraceRead.Dense.scale (f y).val (row y xs).val).val p).val) [] =
        (accumulate xs f ys).val := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [List.foldr_cons, ih, accumulate]

end Folds

variable {I : Type} {X : I → Tree} {L : I → Type} [∀ i, Field (L i)] [∀ i, Pack (L i)]
    {xs ys p : ∀ i, List (L i)} {ps : ∀ i, List (List (L i))} {x y : ∀ i, L i}
    {n : I → ℕ} {f : ∀ i, L i → Run (L i)}

theorem horner_program (e : PField X L) (hx : P X x) (hp : P X p) :
    P X (fun i => (horner (x i) (p i)).val) := by
  refine (hp.foldr_bounded (f := fun i a b => a + x i * b) e.zero ?_ e.bounded).congr
    fun _ => horner_fold _ _
  intro J Y σ s a b ha hb
  exact (e.pull s).add ha ((e.pull s).mul (hx.pull s) hb)

theorem vector_program (e : PField X L) (hx : P X x) (hp : P X ps) :
    P X (fun i => (tabulate (horner (x i)) (ps i)).val) := by
  simp only [tabulate_val]
  apply hp.map
  intro J Y σ s p _ hp'
  exact horner_program (e.pull s) (hx.pull s) hp'

theorem test_program (e : PField X L) (hx : P X x) (hp : P X ps) :
    P X (fun i => (test (x i) (ps i)).val) := by
  refine (e.prod (vector_program e hx hp)).congr fun i => ?_
  simp only [test_val, tabulate_val, horner_val]

variable [∀ i, DecidableEq (L i)]

theorem selection (e : PField X L) (hn : P X n) (hp : P X ps) (hxs : P X xs) :
    P X (fun i => (select (n i) (ps i) (xs i)).val) := by
  simp only [select_val]
  apply P.take _ hn
  apply hxs.filter
  intro J Y σ s x _ hx
  have hz := (e.pull s).isZero (test_program (e.pull s) hx (hp.pull s))
  exact hz.bnot.congr fun i => by simp

omit [∀ i, DecidableEq (L i)] in
theorem update_program (e : PField X L) (hx : P X x) (hy : P X y) (hp : P X p) :
    P X (fun i => (update (x i) (y i) (p i)).val) :=
  e.traceScale (e.inv (e.sub hx hy))
    (e.traceAdd (e.zero.cons hp) (e.traceScale (e.neg hy) hp))

theorem row_program (e : PField X L) (hx : P X x) (hys : P X ys) :
    P X (fun i => (row (x i) (ys i)).val) := by
  refine (hys.foldr (f := fun i y p => if y = x i then p else (update (x i) y p).val)
    e.one.singleton ?_ ?_).congr fun _ => row_fold _ _
  · intro J Y σ s y p hy hp
    exact ((e.pull s).eq hy (hx.pull s)).ite hp (update_program (e.pull s) (hx.pull s) hy hp)
  · obtain ⟨k,hk⟩ := e.bounded.list hys.length_small.succ
    refine ⟨k,fun i j _ => ?_⟩
    rw [row_fold]
    exact hk i ⟨_,(row_len _ _).trans (Nat.succ_le_succ (by rw [List.length_drop]; exact Nat.sub_le _ _))⟩

theorem accumulate_program (e : PField X L) (hxs : P X xs) (hys : P X ys)
    (hf : PF X (fun i x => (f i x).val)) :
    P X (fun i => (accumulate (xs i) (f i) (ys i)).val) := by
  refine (hys.foldr (f := fun i y p =>
    (TraceRead.Dense.add (TraceRead.Dense.scale (f i y).val (row y (xs i)).val).val p).val)
      (P.nil (A := L)) ?_ ?_).congr fun _ => accumulate_fold _ _ _
  · intro J Y σ s y p hy hp
    have E := e.pull s
    exact E.traceAdd (E.traceScale (hf s hy) (row_program E hy (hxs.pull s))) hp
  · obtain ⟨k,hk⟩ := e.bounded.list hxs.length_small.succ
    refine ⟨k,fun i j _ => ?_⟩
    rw [accumulate_fold]
    exact hk i ⟨_,accumulate_len _ _ _⟩

theorem lagrange_program (e : PField X L) (hxs : P X xs) (hn : P X n)
    (hf : PF X (fun i x => (f i x).val)) :
    P X (fun i => (lagrange (n i) (xs i) (f i)).val) :=
  PField.traceKeep (accumulate_program e hxs hxs hf) hn

end ECSolve.Expand.Bits
