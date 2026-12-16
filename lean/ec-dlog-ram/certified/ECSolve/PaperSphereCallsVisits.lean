import ECSolve.PaperSphereCallsWork
namespace ECSolve.ShortBox.Window
open Finset Damping Windows
open ECIdentity.HalfGrid (Choices)
variable {m d n e : ℕ}

/-- Prefixes include the empty point and the complete terminal point.
The enumeration visits every integer up to the truncated square root. -/
def leafVisits : ℕ → ℤ → ℕ
  | 0,_ => 1
  | m+1,D => 1 + ∑ i ∈ Icc (0:ℤ) D.toNat.sqrt, leafVisits m (D-i^2)

private theorem child_nonneg {D i : ℤ} (h : 0 ≤ D) (hi : i ∈ Icc (0:ℤ) D.toNat.sqrt) :
    i^2 ≤ D := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp hi
  have hh := Nat.sqrt_le D.toNat
  have hu := (Int.toNat_le_toNat hb)
  rw [Int.toNat_natCast] at hu
  have hl := (Nat.mul_le_mul hu hu).trans hh
  rw [← Int.toNat_mul ha ha,← sq] at hl
  exact (Int.toNat_le.mp hl).trans_eq (Int.toNat_of_nonneg h)

theorem leaf_pos (m : ℕ) {D : ℤ} (h : 0 ≤ D) : 1 ≤ (leaves m D).card := by
  apply card_pos.mpr
  refine ⟨0,?_⟩
  rw [leaves_eq,ECIdentity.ShortWindow.mem_terminal]
  simp [h]

theorem leaf_count {D : ℤ} (h : 0 ≤ D) :
    leafVisits m D ≤ (m+1)*(leaves m D).card := by
  induction m generalizing D with
  | zero => simpa [leafVisits] using leaf_pos 0 h
  | succ m ih =>
    rw [leafVisits,add_mul,one_mul,add_comm ((m+1)*_)]
    exact Nat.add_le_add (leaf_pos _ h) (by
      rw [leaves,card_map,card_sigma,filter_eq_self.mpr (fun i hi => child_nonneg h hi),mul_sum]
      exact sum_le_sum fun i hi => ih (sub_nonneg.mpr (child_nonneg h hi)))


/-- Count both masks at each step and each recursive level. -/
def treeVisits (m : ℕ) : ℕ → ℕ → ℕ
  | 0,e => leafVisits m ((m:ℤ)*(2^e)^2)
  | n+1,e => 1 + ∑ I ∈ Expansion.masks m,
      (1 + ∑ _ ∈ I.powerset, treeVisits m n (advance e))

private theorem prefix_sum {ι : Type} {s : Finset ι} (hs : s.Nonempty) {a b : ι → ℕ}
    {k : ℕ} (h : ∀ i ∈ s, 1 ≤ b i ∧ a i ≤ k*b i) :
    1 ≤ ∑ i ∈ s, b i ∧ 1 + ∑ i ∈ s, a i ≤ (k+1)*∑ i ∈ s, b i := by
  obtain ⟨j,hj⟩ := hs
  have hp := (h j hj).1.trans (single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) hj)
  refine ⟨hp,?_⟩
  rw [add_mul,one_mul,add_comm (k*_)]
  exact Nat.add_le_add hp (by rw [mul_sum]; exact sum_le_sum fun i hi => (h i hi).2)

theorem tree_visits (m n e : ℕ) :
    let b := foldTrees (m:=m) n e (fun _ => (1:ℕ))
    1 ≤ b ∧ treeVisits m n e ≤ (m+1+2*n)*b := by
  induction n generalizing e with
  | zero =>
    simp only [treeVisits,foldTrees,sum_const,smul_eq_mul,mul_one,mul_zero,add_zero]
    exact ⟨leaf_pos m (by positivity),leaf_count (by positivity)⟩
  | succ n ih =>
    simp only [treeVisits,foldTrees]
    rw [show m+1+2*(n+1) = m+1+2*n+1+1 by omega]
    apply prefix_sum ⟨∅,mem_powerset.mpr (empty_subset _)⟩
    intro i _
    exact prefix_sum ⟨∅,mem_powerset.mpr (empty_subset _)⟩ fun _ _ => ih _

def branchVisits (m e : ℕ) :=
  1 + ∑ _ ∈ Expansion.masks m, treeVisits m (treeDepth e) (e+1)

theorem visits_le (m e : ℕ) :
    branchVisits m e ≤ (m+1+2*treeDepth e+1)*
      foldBranches (m:=m) e (fun _ _ => (1:ℕ)) := by
  unfold branchVisits foldBranches
  exact (prefix_sum (a:=fun _ => treeVisits m (treeDepth e) (e+1))
    (b:=fun _ => foldTrees (m:=m) (treeDepth e) (e+1) (fun _ => (1:ℕ)))
    (s:=Expansion.masks m) ⟨∅,mem_powerset.mpr (empty_subset _)⟩
    (fun _ _ => tree_visits _ _ _)).2

theorem load_visits (l N m e p t : ℕ) (T : Tree m (treeDepth e)) :
    m+1+2*treeDepth e+1 ≤ load l N T (e+1) e p t := by
  unfold load
  generalize 2^(e+1+32) = v
  have hx := count_eq (treeDepth e)
  omega

theorem traversal_bound (l N m e p t : ℕ) :
    branchVisits m e ≤ foldBranches (m:=m) e (fun _ T =>
      Fintype.card (Frequency (axes T (e+1) e)) * load l N T (e+1) e p t) := by
  apply (visits_le m e).trans
  rw [foldBranches_eq _ _ 0 0,foldBranches_eq _ _ 0 0,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_one]
  exact (load_visits _ _ _ _ _ _ _).trans
    (Nat.le_mul_of_pos_left _ Fintype.card_pos)

def executeVisits (w : Fin d → Interval) (M t : ℕ) :=
  ∑ _ : Choices (scales w M t), ∑ _ ∈ range (outer w M t+1),
    ∑ _ ∈ range (inner w M t+1), ∑ _ : Fin d → Bool,
      branchVisits (d+d) (exponent w M t)

theorem visits_work (l N : ℕ) (w : Fin d → Interval) (M t : ℕ) :
    executeVisits w M t ≤ executeWork l N w M t := by
  let e := exponent w M t
  let p := budget (d:=d) e (outer w M t) (inner w M t) (first w M t)
  unfold executeVisits executeWork
  dsimp only
  refine sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    sum_le_sum fun _ _ => (traversal_bound l N (d+d) e p t).trans ?_
  rw [foldBranches_eq _ _ 0 0,foldBranches_eq _ _ 0 0]
  refine sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
  have h (x : ℕ) : x ≤ tariff x := by
    unfold tariff
    exact (((Nat.le_add_right x 2).trans (Nat.le_self_pow (by decide : 12 ≠ 0) _)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 65536))).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  exact h _

end ECSolve.ShortBox.Window
