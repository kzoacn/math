import Enumeration
import ECSolve.IntegralPack

/-!
# A list realization of the integer ellipsoid search

The search visits one suffix layer at a time. Each child is determined
by its parent and its new coordinate, so no duplicate removal is needed.
The sum of the lengths of the noninitial layers is the original count
of all integer extensions.
-/

namespace ECSolve.Integral.Ellipsoid

open Finset BinaryEC.Enumeration

variable {r k : ℕ}

def intervalList (a b : ℤ) : List ℤ :=
  (List.range (b+1-a).toNat).map (fun i : ℕ => a + (i : ℤ))

theorem interval_nodup (a b : ℤ) : (intervalList a b).Nodup :=
  List.nodup_range.map (fun _ _ he => Int.ofNat_inj.mp (add_left_cancel he))

theorem interval_mem (a b z : ℤ) : z ∈ intervalList a b ↔ z ∈ Icc a b := by
  rw [intervalList, List.mem_map, mem_Icc]
  constructor
  · rintro ⟨i,hi,he⟩
    rw [List.mem_range] at hi
    omega
  · intro h
    exact ⟨(z-a).toNat,List.mem_range.mpr (by omega),by omega⟩

def clearedList (t D : ℤ) (N Q : ℕ) : List ℤ :=
  let w : ℤ := Nat.sqrt ((D.natAbs^2 * N)/Q)
  intervalList (-((w-t)/D)) ((w+t)/D)

def branchList (E : IntData r) (x : Point k) : List ℤ :=
  clearedList (E.shift 0 (child 0 x)) (E.T^2) (E.width x).toNat (E.T.natAbs^6)

theorem branch_nodup (E : IntData r) (x : Point k) : (branchList E x).Nodup :=
  interval_nodup _ _

theorem branch_mem (E : IntData r) (x : Point k) (z : ℤ) :
    z ∈ branchList E x ↔ z ∈ E.branch x :=
  interval_mem _ _ z

theorem branch_length (E : IntData r) (x : Point k) :
    (branchList E x).length = (E.branch x).card := by
  rw [← List.toFinset_card_of_nodup (branch_nodup E x)]
  exact congrArg Finset.card (Finset.ext fun z =>
    List.mem_toFinset.trans (branch_mem E x z))

def children (E : IntData r) (x : Point k) : List (Point (k+1)) :=
  (branchList E x).map (fun z => child z x)

def points (E : IntData r) : (k : ℕ) → List (Point k)
  | 0 => if 0 ≤ E.S then [0] else []
  | k+1 => (points E k).flatMap (children E)

theorem child_eq {x y : Point k} {z w : ℤ} (he : child z x = child w y) :
    z = w ∧ x = y := by
  constructor
  · simpa only [child, Fin.cons_zero] using congrFun he 0
  · funext i
    simpa only [child, Fin.cons_succ] using congrFun he i.succ

theorem points_nodup (E : IntData r) (k : ℕ) : (points E k).Nodup := by
  induction k with
  | zero => rw [points]; split <;> simp
  | succ k ih =>
    rw [points, List.nodup_flatMap]
    constructor
    · intro x _
      exact (branch_nodup E x).map (fun _ _ he => (child_eq he).1)
    · apply ih.pairwise_of_forall_ne
      intro x _ y _ hne
      apply List.disjoint_left.mpr
      intro u hu hv
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨w,_,he⟩ := List.mem_map.mp hv
      exact hne (child_eq he).2.symm

theorem points_toFinset (E : IntData r) (k : ℕ) : (points E k).toFinset = E.search k := by
  induction k with
  | zero => rw [points, IntData.search]; split <;> simp
  | succ k ih =>
    rw [points, IntData.search, ← ih]
    ext y
    simp only [List.mem_toFinset, List.mem_flatMap, children, List.mem_map, mem_biUnion,
      mem_image, branch_mem]

theorem point_mem (E : IntData r) (x : Point k) : x ∈ points E k ↔ x ∈ E.search k := by
  rw [← points_toFinset, List.mem_toFinset]

theorem points_length (E : IntData r) (k : ℕ) : (points E k).length = (E.search k).card := by
  rw [← points_toFinset, List.toFinset_card_of_nodup (points_nodup _ _)]

theorem length_succ (E : IntData r) (k : ℕ) :
    (points E (k+1)).length = ∑ x ∈ E.search k, (E.branch x).card := by
  rw [points, List.length_flatMap, ← List.sum_toFinset _ (points_nodup _ _), points_toFinset]
  simp only [children, List.length_map, branch_length]

/-- The counter starts at one, including when a negative radius gives
an empty first layer. -/
def count (E : IntData r) (k : ℕ) := 1 + ∑ j ∈ range k, (points E (j+1)).length

theorem count_zero (E : IntData r) : count E 0 = 1 := by simp [count]

theorem count_succ (E : IntData r) (k : ℕ) :
    count E (k+1) = count E k + (points E (k+1)).length := by
  rw [count, count, sum_range_succ, ← add_assoc]

theorem count_full (E : IntData r) : count E r = E.visits := by
  simp only [count, length_succ, IntData.visits]
  exact congrArg (1+·)
    (Fin.sum_univ_eq_sum_range (fun k => ∑ x ∈ E.search k, (E.branch x).card) r).symm

theorem count_le (E : IntData r) (hk : k ≤ r) : count E k ≤ E.visits := by
  rw [← count_full, count, count]
  exact Nat.add_le_add_left (sum_le_sum_of_subset (range_mono hk)) _

theorem length_le (E : IntData r) (hk : k ≤ r) : (points E k).length ≤ E.visits := by
  apply le_trans _ (count_le E hk)
  cases k with
  | zero => rw [count_zero, points]; split <;> simp
  | succ k => rw [count_succ]; exact Nat.le_add_left _ _

theorem branch_le (E : IntData r) (hk : k < r) {x : Point k} (hx : x ∈ points E k) :
    (E.branch x).card ≤ E.visits := by
  apply le_trans _ (length_le E (k := k+1) hk)
  rw [length_succ]
  exact single_le_sum (f := fun z => (E.branch z).card) (fun _ _ => Nat.zero_le _)
    ((point_mem E x).mp hx)

end ECSolve.Integral.Ellipsoid
