import ECSolve.ColumnsGreedy

/-!
# Fixed finite storage for the trial points

The two summands in the column index type are represented by two vectors.
A table of candidates is built once. Selection reads the stored values
and returns one offset per column.
-/

namespace ECSolve.Columns

open ECIdentity ECIdentity.Digits Finset

variable {d : ℕ} {α K A G : Type*} [Field K] [AddCommGroup A] [AddCommGroup G]

theorem vector_get {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  rw [Vector.getElem_ofFn]

structure Table (α : Type*) (d : ℕ) where
  left : Vector α (2*d-1)
  right : Vector α d

namespace Table

def ofFn (f : Col d → α) : Table α d where
  left := Vector.ofFn (fun i => f (.inl i))
  right := Vector.ofFn (fun i => f (.inr i))

def read (a : Table α d) : Col d → α
  | .inl i => a.left.get i
  | .inr i => a.right.get i

@[simp] theorem read_ofFn (f : Col d → α) (i : Col d) : (ofFn f).read i = f i := by
  cases i <;> simp [read, ofFn, vector_get]

end Table

def indices (d : ℕ) : List (Col d) :=
  (List.finRange (2*d-1)).map Sum.inl ++ (List.finRange d).map Sum.inr

theorem mem_indices (i : Col d) : i ∈ indices d := by
  cases i <;> simp [indices]

theorem indices_length (d : ℕ) : (indices d).length = 3*d-1 := by
  simp [indices]
  omega

theorem indices_nodup (d : ℕ) : (indices d).Nodup := by
  refine List.nodup_append.mpr
    ⟨(List.nodup_finRange _).map Sum.inl_injective, (List.nodup_finRange _).map Sum.inr_injective, ?_⟩
  simp

def others (hd : 0 < d) : List (Col d) :=
  (indices d).filter (fun i => decide (i ≠ first hd))

theorem others_nodup (hd : 0 < d) : (others hd).Nodup :=
  (indices_nodup d).filter _

theorem mem_others (hd : 0 < d) (i : Col d) : i ∈ others hd ↔ i ≠ first hd := by
  simp [others, mem_indices]

theorem first_not_mem (hd : 0 < d) : first hd ∉ others hd := by simp [mem_others]

theorem all_columns (hd : 0 < d) : insert (first hd) (others hd).toFinset = univ := by
  ext i
  simp [mem_others, or_not]

theorem others_length (hd : 0 < d) : (others hd).length = 3*d-2 := by
  have hc := congrArg Finset.card (all_columns hd)
  rw [card_insert_of_notMem (by simpa only [List.mem_toFinset] using first_not_mem hd),
    List.toFinset_card_of_nodup (others_nodup hd), card_univ, column_count] at hc
  omega

abbrev Trials (K : Type*) (d : ℕ) := Table (Vector (Entry K) (6*d+3)) d

def cells (a : Trials K d) (i : Col d) (k : Trial d) := (a.read i).get k

def trials (W : A → K) (e : A) (a : K) (T : Col d → A) (r : Col d) : Trials K d :=
  Table.ofFn (fun i => Vector.ofFn fun k => entry W e a (T i + k.val • T r))

theorem trials_read (W : A → K) (e : A) (a : K) (T : Col d → A) (r i : Col d)
    (k : Trial d) : cells (trials W e a T r) i k = entry W e a (T i + k.val • T r) := by
  simp [cells, trials, vector_get]

theorem trials_ok (F : Frame A K) (T : Col d → A) (r : Col d) :
    holds F T r (cells (trials F.W F.e F.a T r)) := trials_read _ _ _ _ _

variable [DecidableEq K]

def offsets (a : Trials K d) (hd : 0 < d) : Table (Trial d) d :=
  let s := select (cells a) (first hd) (others hd)
  Table.ofFn (offset s)

def rowShift (a : Trials K d) (hd : 0 < d) (i : Col d) : ℕ := ((offsets a hd).read i).val

theorem rowShift_eq (a : Trials K d) (hd : 0 < d) :
    rowShift a hd = shifts (cells a) (first hd) (others hd) := by
  funext i
  rw [rowShift, offsets, Table.read_ofFn]
  rfl

theorem rowShift_le (a : Trials K d) (hd : 0 < d) (i : Col d) :
    rowShift a hd i ≤ 6*d+2 :=
  Nat.le_of_lt_succ ((offsets a hd).read i).isLt

theorem rowShift_ok (F : Frame A K) (π : A →+ G) (hk : ∀ v, F.W v = 0 ↔ π v = 0)
    (hd : 0 < d) (T : Col d → A) (hp : 12*d+6 < addOrderOf (π (T (first hd))))
    {a : Trials K d} (ha : holds F T (first hd) (cells a)) :
    rowShift a hd (first hd) = 0 ∧ Separated univ (π ∘ shift T (first hd) (rowShift a hd)) := by
  have he := shifts_ok F π hk ha hp column_count.le (others hd) (others_nodup hd) (first_not_mem hd)
  rw [all_columns hd, ← rowShift_eq] at he
  exact he

end ECSolve.Columns
