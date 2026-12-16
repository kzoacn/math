import ECSolve.DegreeSystem
import ECSolve.ProjectOrder
import ECSolve.JetInverse

/-!
# Squarefree products for the recovery matrix

Each column carries the finite set of ordinates in its monomial. A scan
of the coordinate list selects the corresponding factors. The supplier of
each factor also supplies its access cost. This separates scanning the
coordinates from obtaining the underlying table cells.
-/

namespace ECSolve.Project
open Finset PowerSeries TraceRead
open ECIdentity.Uniqueness (cut)

variable {ι K : Type*} [Field K] {k m : ℕ}

def scalarProd (v : ι → Run K) : List ι → Run K
  | [] => ⟨1,3⟩
  | i :: s =>
    let a := v i
    let b := scalarProd v s
    ⟨a.val * b.val,a.cost+b.cost+7⟩

def seriesProd (k : ℕ) (v : ι → Run (List K)) : List ι → Run (List K)
  | [] => ⟨[1],3⟩
  | i :: s =>
    let a := v i
    let b := seriesProd k v s
    let z := Jet.mul k a.val b.val
    ⟨z.val,a.cost+b.cost+z.cost+7⟩

theorem scalarProd_val (v : ι → Run K) (s : List ι) :
    (scalarProd v s).val = (s.map fun i => (v i).val).prod := by
  induction s with
  | nil => rfl
  | cons i s ih => simp only [scalarProd,List.map_cons,List.prod_cons,ih]

theorem seriesProd_cut {v : ι → Run (List K)} {V : ι → K⟦X⟧}
    (hv : ∀ i, cut K k (Dense.decode (v i).val : K⟦X⟧) = cut K k (V i)) (s : List ι) :
    cut K k (Dense.decode (seriesProd k v s).val : K⟦X⟧) = cut K k (s.map V).prod := by
  induction s with
  | nil => simp [seriesProd]
  | cons i s ih => rw [List.map_cons,List.prod_cons]; exact Jet.mul_cut (hv i) ih

theorem scalarProd_cost {v : ι → Run K} (hv : ∀ i, (v i).cost ≤ m) (s : List ι) :
    (scalarProd v s).cost ≤ 3 + s.length * (m+7) := by
  induction s with
  | nil => simp [scalarProd]
  | cons i s ih =>
    rw [List.length_cons,Nat.succ_mul]
    simp only [scalarProd]
    have := hv i
    omega

theorem seriesProd_cost (k : ℕ) {v : ι → Run (List K)} (hv : ∀ i, (v i).cost ≤ m)
    (s : List ι) : (seriesProd k v s).cost ≤ 3 + s.length * (m+1536*(k+1)^2+7) := by
  induction s with
  | nil => simp [seriesProd]
  | cons i s ih =>
    have := hv i
    have := Jet.mul_cost k (v i).val (seriesProd k v s).val
    rw [List.length_cons,Nat.succ_mul]
    simp only [seriesProd]
    omega

variable [DecidableEq ι] {s : List ι}

def select (s : List ι) (p : Finset ι) := s.filter fun i => decide (i ∈ p)

theorem select_length (s : List ι) (p : Finset ι) : (select s p).length ≤ s.length :=
  List.length_filter_le _ _

theorem Layout.select_prod (hs : Layout s) {A : Type*} [CommMonoid A]
    (p : Finset ι) (z : ι → A) : ((select s p).map z).prod = ∏ i ∈ p, z i := by
  have he : (select s p).toFinset = p := by
    ext i
    simp [select,hs.covers i]
  have hn : (select s p).Nodup := hs.nodup.filter _
  rw [← List.prod_toFinset z hn,he]

theorem Layout.card_le (hs : Layout s) (p : Finset ι) : p.card ≤ s.length := by
  have he : p ⊆ s.toFinset := fun i _ => List.mem_toFinset.mpr (hs.covers i)
  exact (Finset.card_le_card he).trans (List.toFinset_card_le _)

/-- Allow a full membership scan per coordinate, the cardinality test,
and up to one traversal of a branch built by successive updates per
coordinate. An index comparison is one operation in this model. -/
def selectionCost (s : List ι) (p : Finset ι) :=
  12 * (s.length+1) * (s.length+p.card+2) + 12

theorem selectionCost_le (hs : Layout s) (p : Finset ι) :
    selectionCost s p ≤ 24*(s.length+1)^2 + 12 := by
  unfold selectionCost
  have ht := Nat.mul_le_mul_left (12*(s.length+1))
    (show s.length+p.card+2 ≤ 2*(s.length+1) by have := hs.card_le p; omega)
  nlinarith

end ECSolve.Project
