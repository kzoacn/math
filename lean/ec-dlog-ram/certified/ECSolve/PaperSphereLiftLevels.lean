import ECSolve.PaperSphereParameters

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead FineDigits.Signed Lifted Elimination Compressed
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT

/-- A one-dimensional coefficient scans at most (2H+1)² pairs.
A convolution uses at most H+1 summands per output cell. A selection
or elimination visits H+1 columns, scanning and freezing each row. -/
def rowWork (H : ℕ) := 4096*(H+1)^5

/-- Materialize every new row before the next convolution. This keeps
the preceding products from being recursively evaluated at each use. -/
def packedSystem (A H : ℕ) : ℕ → Run (List (Row (H+1)))
  | 0 =>
    let r := (heads A).map (fun z => freeze (Compressed.row H z))
    ⟨r,(r.length+1)*rowWork H⟩
  | n+1 =>
    let s := packedSystem A H n
    let r := (grow A (Selection.select s.val)).map freeze
    ⟨r,s.cost + (s.val.length + r.length + 2)*rowWork H⟩

theorem packedSystem_eq (A H n : ℕ) :
    (packedSystem A H n).val = Selection.system A H n := by
  induction n with
  | zero => simp [packedSystem,Selection.system]
  | succ n ih =>
    have he : (freeze (n := H+1)) = id := funext freeze_eq
    simp [packedSystem,Selection.system,ih,he]

def stageWork (A H : ℕ) := (2*((A^2+1)*(H+1))+2)*rowWork H

theorem packedSystem_cost (A H n : ℕ) (h : cutoff A (n+1) ≤ H) :
    (packedSystem A H n).cost ≤ (n+1)*stageWork A H := by
  induction n with
  | zero =>
    have ht := (Selection.original 0 h).2.1
    simp only [Selection.system,List.length_map] at ht
    simp only [packedSystem,List.length_map,zero_add,one_mul,stageWork]
    exact Nat.mul_le_mul_right _ (by omega)
  | succ n ih =>
    have h' : cutoff A (n+1) ≤ H := by
      apply le_trans _ h
      unfold cutoff
      gcongr
      omega
    have ht := (Selection.original n h').2.1
    have hs := (Selection.original (n+1) h).2.1
    rw [Selection.system] at hs
    rw [packedSystem,add_mul (n+1) 1,one_mul]
    dsimp only
    refine Nat.add_le_add (ih h') ?_
    rw [packedSystem_eq,List.length_map,stageWork]
    exact Nat.mul_le_mul_right _ (by omega)

def packedSuccessor (A n : ℕ) : Run (Level A (n+1)) := by
  let H := cutoff A (n+1)
  let s := packedSystem A H n
  let c := (eliminate (List.finRange _) s.val).2
  let D := ∏ j, (c j).den
  let t := Vector.ofFn fun j => (c j).num * ((D / (c j).den : ℕ):ℤ)
  have eD : D = (level A n).D := by
    unfold D c s
    rw [packedSystem_eq]
    rfl
  have ew (j : Fin (H+1)) : t[j.val] = (level A n).weight j := by
    unfold t
    rw [Vector.getElem_ofFn]
    unfold D c s
    rw [packedSystem_eq]
    rfl
  refine ⟨⟨D,eD.symm ▸ (level A n).pos,fun j => t[j.val],?_⟩,
    s.cost+(s.val.length+1)*rowWork H⟩
  intro z
  simp only [ew,eD]
  exact (level A n).identity z

theorem packedSuccessor_eq (A n : ℕ) : (packedSuccessor A n).val = level A n := by
  have ext {A m : ℕ} {p q : Level A m} (hd : p.D = q.D) (hw : ∀ j, p.weight j = q.weight j) :
      p = q := by
    cases p
    cases q
    simp only at hd hw
    congr
    exact funext hw
  apply ext
  · simp only [packedSuccessor,packedSystem_eq]; rfl
  · intro j
    simp only [packedSuccessor,packedSystem_eq,Vector.getElem_ofFn]
    rfl

def packedLevel (A : ℕ) : (m : ℕ) → Run (Level A m)
  | 0 => ⟨allLevel A 0,4⟩
  | n+1 => packedSuccessor A n

theorem packedLevel_eq (A m : ℕ) : (packedLevel A m).val = allLevel A m := by
  cases m with
  | zero => rfl
  | succ m => exact packedSuccessor_eq A m

def levelWork (A m : ℕ) := 4+(m+1)*stageWork A (cutoff A m)

theorem packedLevel_cost (A m : ℕ) : (packedLevel A m).cost ≤ levelWork A m := by
  cases m with
  | zero => exact Nat.le_add_right 4 _
  | succ n =>
    let H := cutoff A (n+1)
    apply le_trans _ (Nat.le_add_left _ 4)
    rw [add_mul (n+1) 1,one_mul]
    refine Nat.add_le_add (packedSystem_cost A H n le_rfl) ?_
    have hs := (Selection.original n (show cutoff A (n+1) ≤ H from le_rfl)).2.1
    rw [packedSystem_eq]
    exact Nat.mul_le_mul_right _ (by unfold H at *; omega)

/-- Keep previously prepared levels in the closure chain. Only
dimensions greater than the supplied maximum use the fallback. -/
def levelTable (A : ℕ) : ℕ → Run ((m : ℕ) → Level A m)
  | 0 =>
    let t := packedLevel A 0
    ⟨fun m => if h : 0 = m then h ▸ t.val else (packedLevel A m).val,t.cost+8⟩
  | k+1 =>
    let u := levelTable A k
    let t := packedLevel A (k+1)
    ⟨fun m => if h : k+1 = m then h ▸ t.val else u.val m,u.cost+(t.cost+8)⟩

theorem levelTable_eq (A k : ℕ) : (levelTable A k).val = allLevel A := by
  induction k with
  | zero =>
    funext m
    simp only [levelTable,packedLevel_eq]
    split
    · subst m; rfl
    · rfl
  | succ k ih =>
    funext m
    simp only [levelTable,packedLevel_eq,ih]
    split
    · subst m; rfl
    · rfl

theorem levelWork_mono {A B m n : ℕ} (h : A ≤ B) (hm : m ≤ n) :
    levelWork A m ≤ levelWork B n := by
  unfold levelWork stageWork rowWork cutoff
  gcongr

theorem levelTable_cost (A k : ℕ) :
    (levelTable A k).cost ≤ (k+1)*(levelWork A k+8) := by
  induction k with
  | zero =>
    rw [zero_add,one_mul]
    exact Nat.add_le_add_right (packedLevel_cost A 0) _
  | succ k ih =>
    rw [add_mul (k+1) 1,one_mul]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (levelWork_mono le_rfl (Nat.le_succ _)) _)))
      (Nat.add_le_add_right (packedLevel_cost A (k+1)) _)

end ECSolve.ShortBox.Teich.RAM
