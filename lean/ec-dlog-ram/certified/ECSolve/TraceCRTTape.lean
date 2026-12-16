/-
Adapted from the following BinaryPT modules in Kaiyi Zhang’s binary-dlog project.
Source tree kzoacn/math, commit c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.
TapeColumns, TapeWindow, TapeControl, TapeSweep, TapeSimulate.

MIT License

Copyright (c) 2026 Kaiyi Zhang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import ECSolve.TraceCRTMachine
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Computability.TuringMachine.PostTuringMachine

namespace ECSolve.TraceCRT

/- BinaryPT.TapeColumns -/

/-!
# Aligned binary stacks on one tape

One tape symbol records a bit or a blank for each stack at the same
depth. All stack tops are aligned at the first cell. The first all-blank
column is therefore the exact end of the stored data.
-/

namespace BinaryPT.SingleTape

open StackVM

abbrev Column := Bank (Option Bool)

instance : Inhabited Column := ⟨⟨none, none, none, none, fun _ => none⟩⟩

instance : DecidableEq Column := by
  rintro ⟨a,b,c,d,f⟩ ⟨a',b',c',d',f'⟩
  simp only [Bank.mk.injEq]
  infer_instance

def column (s : Store) (i : ℕ) : Column :=
  ⟨s.main[i]?, s.aux[i]?, s.buffer[i]?, s.marks[i]?, fun j => (s.work j)[i]?⟩

def width (s : Store) : ℕ :=
  max s.main.length (max s.aux.length (max s.buffer.length
    (max s.marks.length (Finset.univ.sup fun j => (s.work j).length))))

def columns (s : Store) : List Column :=
  (List.range (width s)).map (column s)

def embed (b : Bool) : Column := ⟨some b, none, none, none, fun _ => none⟩

theorem embed_injective : Function.Injective embed := by
  intro a b h
  exact Option.some.inj (congrArg Bank.main h)

@[simp] theorem embed_ne_default (b : Bool) : embed b ≠ default := by
  intro h
  have he : some b = (none : Option Bool) := congrArg Bank.main h
  cases he

theorem width_le_iff (s : Store) (i : ℕ) :
    width s ≤ i ↔ s.main.length ≤ i ∧ s.aux.length ≤ i ∧
      s.buffer.length ≤ i ∧ s.marks.length ≤ i ∧ ∀ j, (s.work j).length ≤ i := by
  simp only [width, max_le_iff, Finset.sup_le_iff, Finset.mem_univ, true_implies]

/-- No blank column occurs before the right end, and every later column is blank. -/
theorem column_eq_default_iff (s : Store) (i : ℕ) :
    column s i = default ↔ width s ≤ i := by
  simp only [column, show (default : Column) = ⟨none, none, none, none, fun _ => none⟩ from rfl,
    Bank.mk.injEq, funext_iff, List.getElem?_eq_none_iff, width_le_iff]

theorem column_ne_default_iff (s : Store) (i : ℕ) :
    column s i ≠ default ↔ i < width s :=
  (not_congr (column_eq_default_iff s i)).trans (not_le)

private theorem edit_le (a : Edit) {s : Word} {n : ℕ} (h : s.length ≤ n) :
    (a.apply s).length ≤ n + 2 := by
  cases a <;> simp only [Edit.apply, List.length_cons, List.length_tail] <;> omega

private theorem le_edit {a : Edit} {s : Word} {n : ℕ} (h : (a.apply s).length ≤ n) :
    s.length ≤ n + 2 := by
  cases a <;> simp only [Edit.apply, List.length_cons, List.length_tail] at h <;> omega

theorem width_perform (s : Store) (a : Action) :
    width (perform s a) ≤ width s + 2 := by
  obtain ⟨hm, ha, hb, hd, hw⟩ := (width_le_iff s _).mp le_rfl
  exact (width_le_iff _ _).mpr ⟨edit_le a.main hm, edit_le a.aux ha,
    edit_le a.buffer hb, edit_le a.marks hd, fun j => edit_le (a.work j) (hw j)⟩

/-- A single stack edit discards at most two bits. -/
theorem width_le_perform (s : Store) (a : Action) :
    width s ≤ width (perform s a) + 2 := by
  obtain ⟨hm, ha, hb, hd, hw⟩ := (width_le_iff (perform s a) _).mp le_rfl
  simp only [perform] at hm ha hb hd hw
  exact (width_le_iff _ _).mpr
    ⟨le_edit hm, le_edit ha, le_edit hb, le_edit hd, fun j => le_edit (hw j)⟩

/-- A sweep that emits its first blank has already reached blank input. -/
theorem column_default_of_perform {s : Store} {a : Action} {i : ℕ}
    (h : column (perform s a) i = default) : column s (i + 2) = default :=
  (column_eq_default_iff _ _).mpr ((width_le_perform s a).trans
    (Nat.add_le_add_right ((column_eq_default_iff _ _).mp h) _))

@[simp] theorem length_columns (s : Store) : (columns s).length = width s := by
  simp only [columns, List.length_map, List.length_range]

@[simp] theorem getElem_columns (s : Store) (i : ℕ) (hi : i < (columns s).length) :
    (columns s)[i]'hi = column s i := by
  simp only [columns, List.getElem_map, List.getElem_range]

theorem getD_columns (s : Store) (i : ℕ) :
    (columns s).getD i default = column s i := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < (columns s).length
  · rw [List.getElem?_eq_getElem h, Option.getD_some, getElem_columns]
  · rw [List.getElem?_eq_none (le_of_not_gt h), Option.getD_none]
    exact ((column_eq_default_iff s i).mpr (by simpa using h)).symm

theorem mem_columns_ne_default (s : Store) (c : Column) (hc : c ∈ columns s) :
    c ≠ default := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  rw [getElem_columns, column_ne_default_iff]
  simpa only [length_columns] using hi

@[simp] theorem width_io (bs : Word) : width (io bs []) = bs.length := by
  simp [width, io]

theorem column_io (bs : Word) (i : ℕ) :
    column (io bs []) i = (bs.map embed).getD i default := by
  simp only [column, io, List.getElem?_nil, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bs[i]? <;> rfl

@[simp] theorem columns_io (bs : Word) : columns (io bs []) = bs.map embed := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [getElem_columns, column_io, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

end BinaryPT.SingleTape

/- BinaryPT.TapeWindow -/

/-!
# A finite window for aligned stack edits

When the tape head reads the old column at depth `i + 2`, the control
holds the preceding four columns. A missing predecessor signals the
left boundary even if the first few cells are themselves blank.
-/

namespace BinaryPT.SingleTape

open StackVM

structure Window where
  prev₂ : Option Column
  prev : Option Column
  here : Column
  next : Column
  deriving Fintype, DecidableEq

def initial (c d : Column) : Window := ⟨none, none, c, d⟩

instance : Inhabited Window := ⟨initial default default⟩

def advance (w : Window) (c : Column) : Window := ⟨w.prev, some w.here, w.next, c⟩

def view (c d : Column) : View :=
  ⟨(c.main, d.main), (c.aux, d.aux), (c.buffer, d.buffer), (c.marks, d.marks),
    fun j => (c.work j, d.work j)⟩

private def emitBit (get : Column → Option Bool) (w : Window) (c : Column) :
    Edit → Option Bool
  | .keep => get w.here
  | .pop => get w.next
  | .pop₂ => get c
  | .push b => w.prev.elim (some b) get
  | .push₂ b d => w.prev.elim (some b) fun _ => w.prev₂.elim (some d) get
  | .replace b => w.prev.elim (some b) fun _ => get w.here

/-- One fixed finite table computes the new column on all tracks. -/
def emit (a : Action) (w : Window) (c : Column) : Column :=
  ⟨emitBit Bank.main w c a.main, emitBit Bank.aux w c a.aux,
    emitBit Bank.buffer w c a.buffer, emitBit Bank.marks w c a.marks,
    fun j => emitBit (fun x => x.work j) w c (a.work j)⟩

/-- The invariant for an output depth, independent of the action chosen. -/
def window (s : Store) : ℕ → Window
  | 0 => initial (column s 0) (column s 1)
  | 1 => ⟨none, some (column s 0), column s 1, column s 2⟩
  | i + 2 => ⟨some (column s i), some (column s (i+1)), column s (i+2), column s (i+3)⟩

theorem view_column (s : Store) : view (column s 0) (column s 1) = observe s := by
  simp only [view, column, observe, peek, List.head?_eq_getElem?, List.getElem?_tail]

theorem window_zero (s : Store) : window s 0 = initial (column s 0) (column s 1) := rfl

theorem window_succ (s : Store) (i : ℕ) :
    window s (i+1) = advance (window s i) (column s (i+2)) := by
  match i with
  | 0 | 1 | _ + 2 => rfl

private theorem emitBit_window (s : Store) (i : ℕ) (e : Edit)
    (get : Column → Option Bool) (xs : Word) (h : ∀ j, get (column s j) = xs[j]?) :
    emitBit get (window s i) (column s (i+2)) e = (e.apply xs)[i]? := by
  match i with
  | 0 | 1 | _ + 2 =>
    cases e <;> simp only [window, initial, emitBit, Option.elim, Edit.apply, h,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_tail]

/-- Rewriting the scanned cell realizes the correct bit on every track,
including at or beyond the end of any individual word. -/
theorem emit_window (s : Store) (a : Action) (i : ℕ) :
    emit a (window s i) (column s (i+2)) = column (perform s a) i := by
  have hw (j : Fin 64) := emitBit_window s i (a.work j) (fun c => c.work j) (s.work j)
    (fun _ => rfl)
  rw [emit, emitBit_window s i a.main Bank.main s.main (fun _ => rfl),
    emitBit_window s i a.aux Bank.aux s.aux (fun _ => rfl),
    emitBit_window s i a.buffer Bank.buffer s.buffer (fun _ => rfl),
    emitBit_window s i a.marks Bank.marks s.marks (fun _ => rfl), funext hw]
  rfl

end BinaryPT.SingleTape

/- BinaryPT.TapeControl -/

/-!
# Finite control for the single-tape simulation

Each transition performs one TM0 instruction. The first two input
columns are saved and erased before scanning, so writes trail the
read cursor by two columns. A blank output starts the return sweep.
-/

namespace BinaryPT.SingleTape

open StackVM Turing

/-- The forward state separates writing a column from moving right. -/
inductive Phase (Q : Type) where
  | ready (q : Option Q)
  | toSecond (q : Q) (c : Column)
  | second (q : Q) (c : Column)
  | forward (q : Option Q) (a : Action) (w : Window)
  | sweep (q : Option Q) (a : Action) (w : Window)
  | rewind (q : Option Q)
  deriving Fintype

abbrev Control (m : Machine) := Phase m.Q

instance (m : Machine) : Inhabited (Control m) := ⟨.ready (some m.start)⟩

instance (m : Machine) : Finite (Control m) := by
  let _ := Fintype.ofFinite m.Q
  exact Fintype.finite (inferInstance : Fintype (Phase m.Q))

/-- The complete transition table, including the terminal control. -/
def machine (m : Machine) : TM0.Machine Column (Control m)
  | .ready none, _ => none
  | .ready (some q), c => some (.toSecond q c, .write default)
  | .toSecond q c, _ => some (.second q c, .move .right)
  | .second q c, d =>
      let v := m.trans q (view c d)
      some (.forward v.1 v.2 (initial c d), .write default)
  | .forward q a w, _ => some (.sweep q a w, .move .right)
  | .sweep q a w, c =>
      if emit a w c = default then some (.rewind q, .move .left)
      else some (.forward q a (advance w c), .write (emit a w c))
  | .rewind q, c =>
      if c = default then some (.ready q, .move .right)
      else some (.rewind q, .move .left)

abbrev Cfg (m : Machine) := TM0.Cfg Column (Control m)

/-- Exactly `n` successful TM0 steps. A halt before step `n` yields `none`. -/
def Steps (m : Machine) (n : ℕ) (c d : Cfg m) : Prop :=
  (fun z : Option (Cfg m) => z.bind (TM0.step (machine m)))^[n] (some c) = some d

namespace Steps

variable {m : Machine} {c d e : Cfg m} {i j : ℕ}

theorem refl : Steps m 0 c c := rfl

theorem single (h : TM0.step (machine m) c = some d) : Steps m 1 c d := h

theorem trans (hc : Steps m i c d) (hd : Steps m j d e) : Steps m (i+j) c e := by
  unfold Steps at *
  rw [Nat.add_comm, Function.iterate_add_apply, hc, hd]

theorem reaches (h : Steps m i c d) : TM0.Reaches (machine m) c d := by
  induction i generalizing c with
  | zero =>
    have e : c = d := Option.some.inj h
    subst d
    exact .refl
  | succ i ih =>
    unfold Steps at h
    rw [Function.iterate_succ_apply, Option.bind_some] at h
    cases he : TM0.step (machine m) c with
    | none =>
      rw [he, Function.iterate_fixed (by rfl) i] at h
      contradiction
    | some s =>
      rw [he] at h
      exact .head he (ih h)

end Steps

theorem halt_step (m : Machine) (T : Tape Column) :
    TM0.step (machine m) ⟨.ready none, T⟩ = none := rfl

private theorem write_right (m : Machine) (p q r : Control m) (x : Column)
    (L R : ListBlank Column) (hw : machine m p R.head = some (q, .write x))
    (hr : machine m q x = some (r, .move .right)) :
    Steps m 2 ⟨p, Tape.mk' L R⟩ ⟨r, Tape.mk' (L.cons x) R.tail⟩ := by
  have h₁ : Steps m 1 ⟨p, Tape.mk' L R⟩ ⟨q, (Tape.mk' L R).write x⟩ := by
    apply Steps.single
    rw [TM0.step, Tape.mk'_head, hw]
    rfl
  refine h₁.trans (Steps.single ?_)
  rw [TM0.step]
  change (machine m q x).map _ = _
  rw [hr]
  rfl

private theorem clear_right (m : Machine) (p q r : Control m) (R : ListBlank Column)
    (hw : machine m p R.head = some (q, .write default))
    (hr : machine m q default = some (r, .move .right)) :
    Steps m 2 ⟨p, Tape.mk' default R⟩ ⟨r, Tape.mk' default R.tail⟩ := by
  have h := write_right m p q r default default R hw hr
  have he : (default : ListBlank Column).cons default = default :=
    ListBlank.cons_head_tail default
  rwa [he] at h

/-- Read and clear the two leading columns, even for an empty input. -/
theorem start_steps (m : Machine) (q : m.Q) (R : ListBlank Column) :
    Steps m 4 ⟨.ready (some q), Tape.mk' default R⟩
      ⟨.sweep (m.trans q (view R.head R.tail.head)).1 (m.trans q (view R.head R.tail.head)).2
        (initial R.head R.tail.head), Tape.mk' default R.tail.tail⟩ := by
  let v := m.trans q (view R.head R.tail.head)
  let w := initial R.head R.tail.head
  exact (clear_right m (.ready (some q)) (.toSecond q R.head) (.second q R.head) R rfl rfl).trans
    (clear_right m (.second q R.head) (.forward v.1 v.2 w) (.sweep v.1 v.2 w) R.tail rfl rfl)

/-- A nonblank output column costs one write and one move. -/
theorem sweep_steps (m : Machine) (q : Option m.Q) (a : Action) (w : Window)
    (L R : ListBlank Column) (h : emit a w R.head ≠ default) :
    Steps m 2 ⟨.sweep q a w, Tape.mk' L R⟩
      ⟨.sweep q a (advance w R.head), Tape.mk' (L.cons (emit a w R.head)) R.tail⟩ := by
  refine write_right m _ (.forward q a (advance w R.head)) _ _ L R ?_ rfl
  rw [machine, if_neg h]

/-- The part already crossed is kept in `ys`. Each remaining nonblank
cell costs one left move, and the first blank costs one right move. -/
private theorem rewind_steps (m : Machine) (q : Option m.Q) (xs ys : List Column)
    (hne : ∀ c ∈ xs, c ≠ default) :
    Steps m (xs.length + 1) ⟨.rewind q, (Tape.mk₂ xs ys).move .left⟩
      ⟨.ready q, Tape.mk₁ (xs.reverse ++ ys)⟩ := by
  induction xs generalizing ys with
  | nil =>
    apply Steps.single
    rw [TM0.step]
    change (machine m (.rewind q) default).map _ = _
    rw [machine, if_pos rfl, Option.map_some]
    simp only [Tape.move_left_right, List.reverse_nil, List.nil_append]
    rfl
  | cons x xs ih =>
    have hx := hne x List.mem_cons_self
    have step : Steps m 1 ⟨.rewind q, (Tape.mk₂ (x :: xs) ys).move .left⟩
        ⟨.rewind q, (Tape.mk₂ xs (x :: ys)).move .left⟩ := by
      apply Steps.single
      rw [TM0.step]
      change (machine m (.rewind q) x).map _ = _
      have hm : (Tape.mk₂ (x :: xs) ys).move .left = Tape.mk₂ xs (x :: ys) :=
        Tape.move_left_mk' _ _
      rw [machine, if_neg hx, hm]
      rfl
    have rest := ih (x :: ys) (fun c hc => hne c (List.mem_cons_of_mem _ hc))
    simpa only [List.length_cons, Nat.one_add, List.reverse_cons, List.append_assoc,
      List.singleton_append] using step.trans rest

/-- The first blank result initiates the rewind. If the output is empty
the machine moves left once and immediately returns to its starting cell. -/
theorem finish_steps (m : Machine) (q : Option m.Q) (a : Action) (w : Window)
    (xs : List Column) (h : emit a w default = default) (hne : ∀ c ∈ xs, c ≠ default) :
    Steps m (xs.length + 2) ⟨.sweep q a w, Tape.mk' (ListBlank.mk xs.reverse) default⟩
      ⟨.ready q, Tape.mk₁ xs⟩ := by
  have step : Steps m 1 ⟨.sweep q a w, Tape.mk₂ xs.reverse []⟩
      ⟨.rewind q, (Tape.mk₂ xs.reverse []).move .left⟩ := by
    apply Steps.single
    rw [TM0.step]
    change (machine m (.sweep q a w) default).map _ = _
    rw [machine, if_pos h]
    rfl
  have rest := rewind_steps m q xs.reverse [] (fun c hc => hne c (List.mem_reverse.mp hc))
  change Steps m (xs.length + 1).succ ⟨.sweep q a w, Tape.mk₂ xs.reverse []⟩ _
  simpa only [List.length_reverse, Nat.one_add, List.reverse_reverse, List.append_nil] using
    step.trans rest

end BinaryPT.SingleTape

/- BinaryPT.TapeSweep -/

/-!
# One stack update on a single tape

After `i` output columns have been written, the left half consists of
those columns in reverse order. The head reads input column `i+2` and
the four preceding columns are in the control window. Reading and
erasing the first two columns fixes this offset throughout the sweep.
-/

namespace BinaryPT.SingleTape

open Turing

section Layout

variable {Γ : Type} [Inhabited Γ]

/-- Existing data to the right of the cursor, including the current cell. -/
private def unread (xs : List Γ) (i : ℕ) := ListBlank.mk (xs.drop i)

/-- Already emitted data, nearest cell first. -/
private def written (ys : List Γ) (i : ℕ) := ListBlank.mk (ys.take i).reverse

private theorem unread_head (xs : List Γ) (i : ℕ) :
    (unread xs i).head = xs.getD i default := by
  rw [unread, ListBlank.head_mk, List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases xs.drop i <;> rfl

private theorem unread_tail (xs : List Γ) (i : ℕ) :
    (unread xs i).tail = unread xs (i + 1) := by
  rw [unread, unread, ListBlank.tail_mk, List.tail_drop]

private theorem unread_end {xs : List Γ} {i : ℕ} (h : xs.length ≤ i) :
    unread xs i = default := by
  rw [unread, List.drop_eq_nil_of_le h]
  rfl

private theorem written_cons {ys : List Γ} {i : ℕ} (h : i < ys.length) :
    (written ys i).cons (ys.getD i default) = written ys (i + 1) := by
  rw [written, written, ListBlank.cons_mk, List.getD_eq_getElem _ _ h,
    List.take_succ_eq_append_getElem h, List.reverse_append]
  rfl

private theorem written_end {ys : List Γ} {i : ℕ} (h : ys.length ≤ i) :
    written ys i = ListBlank.mk ys.reverse := by
  rw [written, List.take_of_length_le h]

end Layout

open StackVM

/-- At the start of output column `i`, the input cursor is two cells ahead of the
output index and the control has the corresponding four-column window. -/
private def scanCfg (m : Machine) (q : Option m.Q) (s : Store) (a : Action) (i : ℕ) :
    TM0.Cfg Column (Control m) :=
  ⟨.sweep q a (window s i),
    Tape.mk' (written (columns (perform s a)) i) (unread (columns s) (i + 2))⟩

private theorem begin_scan (m : Machine) (q : m.Q) (s : Store) :
    Steps m 4 ⟨.ready (some q), Tape.mk₁ (columns s)⟩
      (scanCfg m (m.trans q (observe s)).1 s (m.trans q (observe s)).2 0) := by
  have h := start_steps m q (unread (columns s) 0)
  simp only [unread_tail, unread_head, getD_columns, Nat.zero_add, view_column] at h
  exact h

private theorem advance_scan (m : Machine) (q : Option m.Q) (s : Store) (a : Action)
    (i : ℕ) (hi : i < width (perform s a)) :
    Steps m 2 (scanCfg m q s a i) (scanCfg m q s a (i + 1)) := by
  have hn : emit a (window s i) (unread (columns s) (i + 2)).head ≠ default := by
    rw [unread_head, getD_columns, emit_window]
    exact (column_ne_default_iff _ _).mpr hi
  have hw : i < (columns (perform s a)).length := by
    rw [length_columns]
    exact hi
  have h := sweep_steps m q a (window s i) (written (columns (perform s a)) i)
    (unread (columns s) (i + 2)) hn
  rw [unread_head, getD_columns, ← window_succ, emit_window, unread_tail,
    ← getD_columns (perform s a) i, written_cons hw] at h
  exact h

private theorem scan_steps (m : Machine) (q : Option m.Q) (s : Store) (a : Action)
    (i : ℕ) (hi : i ≤ width (perform s a)) :
    Steps m (2 * i) (scanCfg m q s a 0) (scanCfg m q s a i) := by
  induction i with
  | zero =>
    rw [Nat.mul_zero]
    apply Steps.refl
  | succ i ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le hi)).trans (advance_scan m q s a i hi)

/-- At the first blank of the output, the two-cell offset guarantees
that the rest of the input is already blank. This includes empty output. -/
private theorem end_scan (m : Machine) (q : Option m.Q) (s : Store) (a : Action) :
    Steps m (width (perform s a) + 2) (scanCfg m q s a (width (perform s a)))
      ⟨.ready q, Tape.mk₁ (columns (perform s a))⟩ := by
  have hr := width_le_perform s a
  have he := (emit_window s a (width (perform s a))).trans
    ((column_eq_default_iff _ _).mpr le_rfl)
  rw [(column_eq_default_iff _ _).mpr hr] at he
  have h := finish_steps m q a (window s (width (perform s a))) (columns (perform s a))
    he (mem_columns_ne_default _)
  rw [length_columns] at h
  unfold scanCfg
  rw [written_end (length_columns _).le, unread_end ((length_columns _).le.trans hr)]
  exact h

/-- Simulate one nonterminal stack transition. Four steps prepare the
window, two steps produce each output column, and the return to the
left boundary costs the output width plus two steps. -/
theorem simulate_step (m : Machine) (q : m.Q) (s : Store) :
    Steps m (6 + 3 * width (m.step (some q, s)).2)
      ⟨.ready (some q), Tape.mk₁ (columns s)⟩
      ⟨.ready (m.step (some q, s)).1, Tape.mk₁ (columns (m.step (some q, s)).2)⟩ := by
  let v := m.trans q (observe s)
  let w := width (perform s v.2)
  have h := ((begin_scan m q s).trans (scan_steps m v.1 s v.2 w le_rfl)).trans
    (end_scan m v.1 s v.2)
  have he : 4 + 2 * w + (width (perform s v.2) + 2) = 6 + 3 * w := by
    unfold w
    omega
  rw [he] at h
  exact h

end BinaryPT.SingleTape

/- BinaryPT.TapeSimulate -/

/-!
# Quadratic simulation by a standard single-tape machine

One stack transition costs six steps plus three times the output width.
The width grows by at most two per transition. Summing this progression
bounds the number of successful TM0 steps through the first halt.
-/

namespace BinaryPT.SingleTape

open StackVM Turing

private theorem duration_step {w w' j n : ℕ} (hw : w' ≤ w + 2)
    (hj : j ≤ 3 * n * (w' + n + 3)) :
    6 + 3 * w' + j ≤ 3 * (n + 1) * (w + (n + 1) + 3) := by
  calc
    _ ≤ 6 + 3 * (w + 2) + 3 * n * (w + 2 + n + 3) :=
      Nat.add_le_add (by omega) (hj.trans (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega

variable {m : Machine} {n : ℕ}

/-- The bound also covers halted initial configurations and unused stack time. -/
theorem simulate_executes {c : m.State} {t : Store} (h : m.Executes c t n) :
    ∃ j, j ≤ 3 * n * (width c.2 + n + 3) ∧
      Steps m j ⟨.ready c.1, Tape.mk₁ (columns c.2)⟩ ⟨.ready none, Tape.mk₁ (columns t)⟩ := by
  induction h with
  | done => exact ⟨0, Nat.zero_le _, .refl⟩
  | @next q s t n _ ih =>
    obtain ⟨j, hj, hr⟩ := ih
    have hw : width (m.step (some q, s)).2 ≤ width s + 2 :=
      width_perform s (m.trans q (observe s)).2
    exact ⟨_, duration_step hw hj, (simulate_step m q s).trans hr⟩

variable {x y : Word}

/-- The standard initial and final tapes use only the two embedded symbols.
The entire tape, including all auxiliary tracks, is restored at the halt. -/
theorem simulate_tight (h : m.Runs (io x []) (io y []) n) :
    ∃ j, j ≤ 3 * n * (x.length + n + 3) ∧
      Steps m j (TM0.init (x.map embed)) ⟨.ready none, Tape.mk₁ (y.map embed)⟩ ∧
      TM0.step (machine m) ⟨.ready none, Tape.mk₁ (y.map embed)⟩ = none := by
  obtain ⟨j, hj, hr⟩ := simulate_executes h
  simp only [width_io, columns_io] at hj hr
  exact ⟨j, hj, hr, halt_step _ _⟩

theorem simulate (h : m.Runs (io x []) (io y []) n) :
    ∃ j, j ≤ 16 * n * (x.length + n + 1) ∧
      Steps m j (TM0.init (x.map embed)) ⟨.ready none, Tape.mk₁ (y.map embed)⟩ ∧
      TM0.step (machine m) ⟨.ready none, Tape.mk₁ (y.map embed)⟩ = none := by
  obtain ⟨j, hj, hr⟩ := simulate_tight h
  refine ⟨j, hj.trans ?_, hr⟩
  rw [Nat.mul_right_comm 3 n, Nat.mul_right_comm 16 n]
  exact Nat.mul_le_mul_right n (by omega)

/-- Mathlib's partial evaluator returns precisely the embedded output word. -/
theorem eval_eq (h : m.Runs (io x []) (io y []) n) :
    TM0.eval (machine m) (x.map embed) = Part.some (ListBlank.mk (y.map embed)) := by
  obtain ⟨_, _, hr, hh⟩ := simulate h
  have he : StateTransition.eval (TM0.step (machine m)) (TM0.init (x.map embed)) =
      Part.some ⟨.ready none, Tape.mk₁ (y.map embed)⟩ :=
    Part.eq_some_iff.mpr (StateTransition.mem_eval.mpr ⟨hr.reaches, hh⟩)
  rw [TM0.eval, he, Part.map_some]
  exact congrArg Part.some (Tape.mk'_right₀ _ _)

end BinaryPT.SingleTape

#print axioms BinaryPT.SingleTape.simulate_tight
#print axioms BinaryPT.SingleTape.eval_eq

end ECSolve.TraceCRT
