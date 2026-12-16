/-
Adapted from Kaiyi Zhang’s binary-dlog project, kzoacn/math commit
c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.
BinaryLog.Eliminate and the particular-solution routines in BinaryTwo.Cached.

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

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Deterministic elimination over an arbitrary field

Columns are stored as lists of coordinates. For each new row, the first
column with nonzero evaluation is divided by that evaluation. Its multiples
clear the row on every column. If the row is already zero on the current
span the update acts as the identity. A final normalization of the extra
homogeneous coordinate solves any consistent affine system.
-/

namespace ECSolve.QuotientLinear.Eliminate

open Matrix

variable {K I J : Type*} [Field K]

structure Column (I K : Type*) where
  entries : List (I × K)

def save (cols : List I) (x : I → K) : Column I K :=
  ⟨cols.map fun i => (i,x i)⟩

variable [DecidableEq I]

def Column.read (v : Column I K) : I → K := fun i => (v.entries.lookup i).getD 0

theorem read_save {cols : List I} (hc : ∀ i, i ∈ cols) (x : I → K) :
    (save cols x).read = x := by
  funext i
  have hi := hc i
  clear hc
  unfold Column.read save
  induction cols with
  | nil => simp at hi
  | cons j js ih =>
    by_cases he : i = j
    · subst j
      simp
    · have hjs := (List.mem_cons.mp hi).resolve_left he
      simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr he] using ih hjs

def space (vs : List (Column I K)) : Submodule K (I → K) :=
  Submodule.span K {x | ∃ v ∈ vs, v.read = x}

theorem read_mem {vs : List (Column I K)} {v : Column I K} (hv : v ∈ vs) :
    v.read ∈ space vs := Submodule.subset_span ⟨v,hv,rfl⟩

theorem space_induct {vs : List (Column I K)} {x : I → K} {P : (I → K) → Prop}
    (hx : x ∈ space vs) (mem : ∀ v ∈ vs, P v.read) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (a : K) x, P x → P (a • x)) : P x := by
  refine Submodule.span_induction (p := fun y _ => P y) ?_ zero
    (fun x y _ _ => add x y) (fun a x _ => smul a x) hx
  rintro _ ⟨v,hv,rfl⟩
  exact mem v hv

variable [Fintype I] [DecidableEq K]

/-- First nonzero evaluation, normalized to one. A missing pivot
represents a redundant row. -/
def pivot (r : I → K) (vs : List (Column I K)) : I → K :=
  match vs.find? (fun v => decide (r ⬝ᵥ v.read ≠ 0)) with
  | none => 0
  | some v => (r ⬝ᵥ v.read)⁻¹ • v.read

theorem pivot_spec (r : I → K) (vs : List (Column I K)) :
    pivot r vs ∈ space vs ∧
      (r ⬝ᵥ pivot r vs = 1 ∨ ∀ x ∈ space vs, r ⬝ᵥ x = 0) := by
  unfold pivot
  split
  next he =>
    refine ⟨(space vs).zero_mem,Or.inr fun x hx => ?_⟩
    refine space_induct (P := fun z => r ⬝ᵥ z = 0) hx ?_ (dotProduct_zero r) ?_ ?_
    · intro v hv
      have ht := List.find?_eq_none.mp he v hv
      simpa using ht
    · intro y z hy hz
      rw [dotProduct_add,hy,hz,zero_add]
    · intro a y hy
      rw [dotProduct_smul,hy,smul_zero]
  next v he =>
    have ht := List.find?_some he
    have hv : r ⬝ᵥ v.read ≠ 0 := of_decide_eq_true ht
    refine ⟨(space vs).smul_mem _ (read_mem (List.mem_of_find?_eq_some he)),Or.inl ?_⟩
    rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ hv]

def clear (r u x : I → K) : I → K := x - (r ⬝ᵥ x) • u

def eliminate (cols : List I) (r : I → K) (vs : List (Column I K)) :
    List (Column I K) :=
  let u := (save cols (pivot r vs)).read
  vs.map fun v => save cols (clear r u v.read)

variable {cols : List I} {vs : List (Column I K)} {r x : I → K}

private theorem clear_mem (hc : ∀ i, i ∈ cols) (r : I → K) (hx : x ∈ space vs) :
    clear r (pivot r vs) x ∈ space (eliminate cols r vs) := by
  let W := space (eliminate cols r vs)
  refine space_induct (P := fun z => clear r (pivot r vs) z ∈ W) hx ?_ ?_ ?_ ?_
  · intro v hv
    have h : save cols (clear r (pivot r vs) v.read) ∈ eliminate cols r vs := by
      simp only [eliminate,read_save hc]
      exact List.mem_map.mpr ⟨v,hv,rfl⟩
    simpa only [read_save hc] using read_mem h
  · simp only [clear,dotProduct_zero,zero_smul,sub_zero]
    exact W.zero_mem
  · intro y z hy hz
    rw [clear,dotProduct_add,add_smul,add_sub_add_comm]
    exact W.add_mem hy hz
  · intro a y hy
    rw [clear,dotProduct_smul,smul_eq_mul,SemigroupAction.mul_smul,← smul_sub]
    exact W.smul_mem _ hy

theorem eliminate_iff (hc : ∀ i, i ∈ cols) (r : I → K) (vs : List (Column I K)) (x : I → K) :
    x ∈ space (eliminate cols r vs) ↔ x ∈ space vs ∧ r ⬝ᵥ x = 0 := by
  constructor
  · intro hx
    refine space_induct (P := fun z => z ∈ space vs ∧ r ⬝ᵥ z = 0) hx ?_
      ⟨(space vs).zero_mem,dotProduct_zero _⟩ ?_ ?_
    · intro w hw
      simp only [eliminate,read_save hc] at hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      rw [read_save hc,clear]
      obtain ⟨hu,he⟩ := pivot_spec r vs
      refine ⟨(space vs).sub_mem (read_mem hv) ((space vs).smul_mem _ hu),?_⟩
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
      rcases he with he | he
      · rw [he,mul_one,sub_self]
      · rw [he _ (read_mem hv),zero_mul,sub_zero]
    · rintro y z ⟨hy,hy'⟩ ⟨hz,hz'⟩
      exact ⟨(space vs).add_mem hy hz,by rw [dotProduct_add,hy',hz',zero_add]⟩
    · rintro a y ⟨hy,hy'⟩
      exact ⟨(space vs).smul_mem a hy,by rw [dotProduct_smul,hy',smul_zero]⟩
  · rintro ⟨hx,hz⟩
    simpa only [clear,hz,zero_smul,sub_zero] using clear_mem hc r hx

def standard (K : Type*) [Field K] (cols : List I) : List (Column I K) :=
  cols.map fun i => save cols (Pi.single i 1)

omit [DecidableEq K] in
theorem standard_all (hc : ∀ i, i ∈ cols) (x : I → K) : x ∈ space (standard K cols) := by
  have hsum : x = ∑ i, x i • (Pi.single i 1 : I → K) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hsum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  have hi : save cols (Pi.single i 1) ∈ standard K cols := List.mem_map.mpr ⟨i,hc i,rfl⟩
  simpa only [read_save hc] using read_mem hi

def kernel (A : Matrix J I K) (cols : List I) : List J → List (Column I K)
  | [] => standard K cols
  | j::js => eliminate cols (A j) (kernel A cols js)

theorem kernel_length (A : Matrix J I K) (cols : List I) (rows : List J) :
    (kernel A cols rows).length = cols.length := by
  induction rows with
  | nil => simp [kernel,standard]
  | cons j js ih => simp [kernel,eliminate,ih]

theorem kernel_iff_list (A : Matrix J I K) (hc : ∀ i, i ∈ cols)
    (rows : List J) (x : I → K) :
    x ∈ space (kernel A cols rows) ↔ ∀ j ∈ rows, A j ⬝ᵥ x = 0 := by
  induction rows with
  | nil => simp [kernel,standard_all hc]
  | cons j js ih =>
    rw [kernel,eliminate_iff hc,ih,List.forall_mem_cons,and_comm]

theorem kernel_iff (A : Matrix J I K) {rows : List J}
    (hr : ∀ j, j ∈ rows) (hc : ∀ i, i ∈ cols) (x : I → K) :
    x ∈ space (kernel A cols rows) ↔ ∀ j, A j ⬝ᵥ x = 0 := by
  rw [kernel_iff_list A hc]
  exact ⟨fun h j => h j (hr j),fun h j _ => h j⟩

def augment (A : Matrix J I K) (b : J → K) : Matrix J (Option I) K :=
  Matrix.of fun j i => i.elim (-b j) (A j)

omit [DecidableEq I] [DecidableEq K] in
theorem augment_dot (A : Matrix J I K) (b : J → K) (j : J) (x : Option I → K) :
    augment A b j ⬝ᵥ x = -b j * x none + A j ⬝ᵥ (fun i => x (some i)) := by
  rw [dotProduct,Fintype.sum_option]
  rfl

/-- The order of rows and columns is explicit. Duplicate indices are
harmless, and the matrix may be rectangular or singular. -/
def solve (A : Matrix J I K) (b : J → K) (rows : List J) (cols : List I) : I → K :=
  let cs := none :: cols.map some
  let y := pivot (Pi.single none 1) (kernel (augment A b) cs rows)
  fun i => y (some i)

theorem solve_correct (A : Matrix J I K) (b : J → K) (rows : List J) (cols : List I)
    (hr : ∀ j, j ∈ rows) (hc : ∀ i, i ∈ cols) (hex : ∃ x, A *ᵥ x = b) :
    A *ᵥ solve A b rows cols = b := by
  let cs := none :: cols.map some
  have hcs : ∀ i, i ∈ cs := by
    rintro (_ | i)
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hc i,rfl⟩)
  let vs := kernel (augment A b) cs rows
  let r : Option I → K := Pi.single none 1
  have hr' (x : Option I → K) : r ⬝ᵥ x = x none := by
    rw [show r = Pi.single none 1 from rfl,single_dotProduct,one_mul]
  obtain ⟨x,hx⟩ := hex
  let z : Option I → K := fun i => i.elim 1 x
  have hz : z ∈ space vs := by
    apply (kernel_iff _ hr hcs _).mpr
    intro j
    rw [augment_dot]
    change -b j * 1 + (A *ᵥ x) j = 0
    rw [hx,mul_one,neg_add_cancel]
  obtain ⟨hy,ht⟩ := pivot_spec r vs
  have hn := ht.resolve_right fun he => one_ne_zero ((hr' z).symm.trans (he z hz))
  rw [hr'] at hn
  funext j
  have h := (kernel_iff _ hr hcs _).mp hy j
  rw [augment_dot,hn,mul_one,neg_add_eq_zero] at h
  exact h.symm

end ECSolve.QuotientLinear.Eliminate


/-!
# Cached elimination of an augmented system

The augmented matrix is stored before elimination. At each step the
algorithm saves the dot products with the current row and uses one
normalized pivot to update all the columns.
-/

namespace ECSolve.QuotientLinear.Cached

open Matrix ECSolve.QuotientLinear.Eliminate

variable {K I J : Type*} [Field K] [DecidableEq I] [Fintype I] [DecidableEq K]

/-- Store the row of scalar products before any column is changed. -/
def scores (r : I → K) (vs : List (Column I K)) : List (Column I K × K) :=
  vs.map (fun v => (v,r ⬝ᵥ v.read))

/-- The first nonzero score identifies the pivot, including its scale. -/
def pick (ws : List (Column I K × K)) : I → K :=
  match ws.find? (fun w => decide (w.2 ≠ 0)) with
  | none => 0
  | some w => w.2⁻¹ • w.1.read

theorem pick_scores (r : I → K) (vs : List (Column I K)) :
    pick (scores r vs) = pivot r vs := by
  simp only [pick, scores, List.find?_map, Function.comp_def, pivot]
  cases vs.find? (fun v => decide (r ⬝ᵥ v.read ≠ 0)) <;> rfl

/-- The normalizing factor and the old column are fixed before the
coordinate loop starts. -/
def update (cs : List I) (u : Column I K) (w : Column I K × K) : Column I K :=
  save cs (fun i => w.1.read i - w.2 * u.read i)

def step (cs : List I) (r : I → K) (vs : List (Column I K)) : List (Column I K) :=
  let ws := scores r vs
  let u := save cs (pick ws)
  ws.map (update cs u)

theorem step_eq (cs : List I) (r : I → K) (vs : List (Column I K)) :
    step cs r vs = eliminate cs r vs := by
  rw [step]; dsimp only; rw [pick_scores, scores, List.map_map]
  rfl

/-- No access to the original coefficient function occurs after this
list has been constructed. -/
def store (A : Matrix J I K) (cs : List I) (rs : List J) : List (Column I K) :=
  rs.map (fun j => save cs (A j))

def run (cs : List I) : List (Column I K) → List (Column I K)
  | [] => standard K cs
  | r :: rs => step cs r.read (run cs rs)

def cachedKernel (A : Matrix J I K) (cs : List I) (rs : List J) : List (Column I K) :=
  run cs (store A cs rs)

theorem cachedKernel_eq (A : Matrix J I K) {cs : List I} (hc : ∀ i, i ∈ cs) (rs : List J) :
    cachedKernel A cs rs = kernel A cs rs := by
  unfold cachedKernel store
  induction rs with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,run,read_save hc,step_eq,ih,kernel]

omit [DecidableEq K] [DecidableEq I] [Fintype I] in
theorem augmented_cover {cs : List I} (hc : ∀ i, i ∈ cs) :
    ∀ i, i ∈ none :: cs.map some := by
  rintro (_ | i)
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hc i,rfl⟩)

/-- Save a normalized particular solution once. The same operation also
works on a stored augmented kernel from the second interpolation. -/
def particular (cs : List I) (vs : List (Column (Option I) K)) : Column I K :=
  let y := pick (scores (Pi.single none 1) vs)
  save cs (fun i => y (some i))

theorem particular_eq (A : Matrix J I K) (b : J → K)
    {cs : List I} (hc : ∀ i, i ∈ cs) (rs : List J) :
    (particular cs (cachedKernel (augment A b) (none :: cs.map some) rs)).read =
      solve A b rs cs := by
  rw [cachedKernel_eq _ (augmented_cover hc), particular, pick_scores, read_save hc]
  rfl

end ECSolve.QuotientLinear.Cached

namespace ECSolve.QuotientLinear

variable {α β K : Type*} [Field K] [DecidableEq K] [Fintype β] [DecidableEq β]

/-- Materialize the entire solution once, in the supplied column order.
Repeated coordinates and redundant rows are allowed. -/
def result (M : α → β → K) (b : α → K) (rows : List α) (cols : List β) :
    Eliminate.Column β K :=
  Cached.particular cols
    (Cached.cachedKernel (Eliminate.augment (Matrix.of M) b) (none :: cols.map some) rows)

/-- A deterministic candidate, with correctness on every consistent
system. Neither squareness nor full rank is required. -/
def solve (M : α → β → K) (b : α → K) (rows : List α) (cols : List β) : β → K :=
  (result M b rows cols).read

theorem solve_correct (M : α → β → K) (b : α → K) (rows : List α) (cols : List β)
    (hr : ∀ i, i ∈ rows) (hc : ∀ j, j ∈ cols)
    (hex : ∃ x : β → K, ∀ i, ∑ j, M i j * x j = b i) (i : α) :
    ∑ j, M i j * solve M b rows cols j = b i := by
  obtain ⟨x,hx⟩ := hex
  rw [solve,result,Cached.particular_eq _ _ hc]
  exact congrFun (Eliminate.solve_correct (Matrix.of M) b rows cols hr hc ⟨x,funext hx⟩) i

/-- A final substitution detects an inconsistent system. -/
def check (M : α → β → K) (b : α → K) (rows : List α) (cols : List β) : Bool :=
  let x := solve M b rows cols
  rows.all fun i => decide (∑ j, M i j * x j = b i)

theorem check_iff (M : α → β → K) (b : α → K) (rows : List α) (cols : List β)
    (hr : ∀ i, i ∈ rows) (hc : ∀ j, j ∈ cols) :
    check M b rows cols = true ↔ ∃ x : β → K, ∀ i, ∑ j, M i j * x j = b i := by
  simp only [check,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨_,fun i => h i (hr i)⟩,fun h i _ => solve_correct M b rows cols hr hc h i⟩

end ECSolve.QuotientLinear
