import ECSolve.PaperWeightBounds

/-! Original product selection for rational common weights (§5.1).
Only the working copy changes under elimination. Each subsequent convolution
therefore starts with actual theta coefficients, even after many rounds. -/
namespace ECSolve.ShortBox.Selection
open Elimination Compressed ECSolve.ShortBox.Theta WeightBounds

variable {N A H : ℕ}
abbrev Tagged (N : ℕ) := Row N × Row N

def pick (i : Fin N) (xs : List (Tagged N)) :=
  xs.find? fun r => decide (r.2.1 i ≠ 0)

def reduce (i : Fin N) (p : Tagged N) (r : Tagged N) : Tagged N :=
  (r.1, Elimination.erase i p.2 r.2)

def chooseRows : List (Fin N) → List (Tagged N) → List (Row N)
  | [], _ => []
  | i::is, xs =>
    match pick i xs with
    | none => chooseRows is xs
    | some p => p.1 :: chooseRows is (xs.map (reduce i p))

theorem choose_spec (cols : List (Fin N)) (xs : List (Tagged N)) (y : Answer N)
    (hy : ∀ r ∈ xs, eval y r.2 = 0)
    (hz : ∀ r ∈ xs, ∀ j, j ∉ cols → r.2.1 j = 0) :
    chooseRows cols xs ⊆ xs.map Prod.fst ∧
    (chooseRows cols xs).length ≤ cols.length ∧
    ∀ L : Row N →ₗ[ℚ] ℚ, (∀ r ∈ xs, L r.1 = L r.2) →
      (vanish L (chooseRows cols xs) ↔ ∀ r ∈ xs, L r.1 = 0) := by
  induction cols generalizing xs with
  | nil =>
    refine ⟨by simp [chooseRows],le_rfl,fun L h => iff_of_true (by simp [chooseRows,vanish]) ?_⟩
    intro r hr
    have he : r.2.1 = 0 := funext fun j => hz r hr j (by simp)
    have hb := hy r hr
    change (∑ i, y i*r.2.1 i) - r.2.2 = 0 at hb
    simp [he] at hb
    have e : r.2 = 0 := Prod.ext he hb
    rw [h r hr,e,map_zero]
  | cons i is ih =>
    rw [chooseRows]
    cases he : pick i xs with
    | none =>
      have hi := List.find?_eq_none.mp he
      obtain ⟨hs,hc,hl⟩ := ih xs hy (by
        intro r hr j hj
        by_cases e : i = j
        · subst j; simpa using hi r hr
        exact hz r hr j (by simp [hj,Ne.symm e]))
      exact ⟨hs,hc.trans (Nat.le_succ _),hl⟩
    | some p =>
      have hp : p ∈ xs := List.mem_of_find?_eq_some he
      have hn : p.2.1 i ≠ 0 := by simpa using List.find?_some he
      obtain ⟨hs,hc,hl⟩ := ih (xs.map (reduce i p)) (by
        intro r hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        exact (erase_eq _ _ _ _ (hy p hp)).trans (hy s hs)) (by
        intro r hr j hj
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        by_cases e : i = j
        · subst j; simp [reduce,Elimination.erase,div_mul_cancel₀ _ hn]
        have hj' : j ∉ i::is := by simp [hj,Ne.symm e]
        simp [reduce,Elimination.erase,hz s hs j hj',hz p hp j hj'])
      simp only [List.map_map] at hs
      refine ⟨List.cons_subset.mpr ⟨List.mem_map.mpr ⟨_,hp,rfl⟩,hs⟩,
        Nat.succ_le_succ hc,fun L h => ?_⟩
      constructor
      · intro hv r hr
        have hzero := (h p hp).symm.trans (hv _ List.mem_cons_self)
        refine (hl L ?_).mp (fun x hx => hv x (List.mem_cons_of_mem _ hx))
          (reduce i p r) (List.mem_map.mpr ⟨_,hr,rfl⟩)
        intro x hx
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
        exact (h s hs).trans (erase_eq _ _ _ _ hzero).symm
      · intro hv x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hv p hp
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (hs hx)
        exact hv s hs

def select (xs : List (Row N)) :=
  chooseRows (List.finRange N) (xs.map fun r => (r,r))

theorem select_spec (xs : List (Row N)) (y : Answer N) (hy : vanish (eval y) xs) :
    select xs ⊆ xs ∧ (select xs).length ≤ N ∧
      ∀ L : Row N →ₗ[ℚ] ℚ, vanish L (select xs) ↔ vanish L xs := by
  obtain ⟨hs,hc,hl⟩ := choose_spec (List.finRange N) (xs.map fun r => (r,r)) y
    (by simpa [vanish] using hy) (by simp)
  refine ⟨?_,?_,fun L => ?_⟩
  · simpa [select,Function.comp_def] using hs
  · simpa [select] using hc
  · simpa [select,vanish] using hl L (by simp)

def system (A H : ℕ) : ℕ → List (Row (H+1))
  | 0 => (heads A).map (row H)
  | n+1 => grow A (select (system A H n))

theorem original (n : ℕ) (hh : cutoff A (n+1) ≤ H) :
    Equivalent A (n+1) H (system A H n) ∧
    (system A H n).length ≤ (A^2+1)*(H+1) ∧
    ∀ r ∈ system A H n, ∃ z : Label A (n+1), r = row H z := by
  induction n with
  | zero =>
    have he := Compressed.system_spec 0 hh
    refine ⟨he.1,he.2,fun r hr => ?_⟩
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨z,rfl⟩
  | succ n ih =>
    have hle : cutoff A (n+1) ≤ H := by
      refine le_trans ?_ hh
      unfold cutoff
      gcongr
      omega
    obtain ⟨he,_,ho⟩ := ih hle
    obtain ⟨hs,hc,hl⟩ := select_spec _ _ (consistent he hle).solves
    rw [system]
    refine ⟨grow_eq (fun L => (hl L).trans (he L)),?_,?_⟩
    · simp only [grow,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate,
        smul_eq_mul,heads,List.length_ofFn]
      exact Nat.mul_le_mul_left _ hc
    · intro r hr
      obtain ⟨a,_,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
      obtain ⟨z,rfl⟩ := ho x (hs hx)
      let b : Label A (n+1+1) := Fin.cons (a 0) z
      have ha : headLabel b = a := by funext i; rw [Subsingleton.elim i 0]; rfl
      have ht : tailLabel b = z := by funext i; simp [tailLabel,b]
      exact ⟨b,by simpa only [ha,ht] using (multiply_row (H := H) b)⟩

theorem integral (n : ℕ) (hh : cutoff A (n+1) ≤ H) (r : Row (H+1))
    (hr : r ∈ system A H n) :
    r.2 = 1 ∧ ∀ j, ∃ k : ℕ, k ≤ entries H (n+1) ∧ r.1 j = (k:ℚ) := by
  obtain ⟨z,rfl⟩ := (original n hh).2.2 r hr
  exact ⟨rfl,fun j => ⟨_,entry z j,rfl⟩⟩

@[inline] abbrev weights (A n : ℕ) : Answer (cutoff A (n+1)+1) :=
  (eliminate (List.finRange _) (system A (cutoff A (n+1)) n)).2

theorem weights_correct (A n : ℕ) (z : Label A (n+1)) :
    ∑ j, weights A n j * coeff A z j = 1 := by
  have h := (original (A := A) n le_rfl).1
  exact sub_eq_zero.mp ((h _).mp (consistent h le_rfl).solves z)

end ECSolve.ShortBox.Selection
