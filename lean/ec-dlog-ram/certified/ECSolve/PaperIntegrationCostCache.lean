import ECSolve.PaperIntegrationCost

/-! Cache one sample vector per prefix row. Coefficient reads use
constant-cost array indexing and never invoke the scalar evaluator. -/
namespace ECSolve.Integration
open Expand Expand.Dense TraceRead Finset ECIdentity ECIdentity.Digits
attribute [local instance] Pullback.colOrder
variable {L : Type*} [Field L] {B d N K : ℕ} {w : Word B d}
    {ξ a : L} (init : EdgeSlot d → Run (List L))
    (solve : List L → Request w → Run L)

theorem read_ext (hξ : ξ ≠ 0) (sep : Geometric.Separated ξ N)
    {i : ℕ} (hi : i < N) (f g : ℕ → Run L) (he : ∀ j < N, (f j).val = (g j).val) :
    (Geometric.read ξ N i f).val = (Geometric.read ξ N i g).val := by
  have eq (v : ℕ → Run L) :
      (Geometric.read ξ N i v).val = Geometric.coefficient ξ N i (fun j => (v j).val) := by
    simp only [Geometric.read,Geometric.loop_value,(Geometric.numerator_spec ξ N i).1,
      (Geometric.denominator_spec ξ N).1,Geometric.coefficient,Geometric.start]
  rw [eq,eq,Geometric.coefficient_eq sep hξ hi,Geometric.coefficient_eq sep hξ hi]
  refine congrArg (fun p : Polynomial L => p.coeff i) ?_
  exact Lagrange.interpolate_eq_of_values_eq_on _ _ fun j hj => he _ (mem_range.mp hj)

def lookup (xs : Array L) (j : ℕ) : Run L := ⟨xs[j]?.getD 0,4⟩

def cachedOne (ξ a : L) (N i : ℕ) (xs : Array L) : Run L :=
  let t := Geometric.read ξ N i (lookup xs)
  ⟨t.val / a^i,t.cost + 5⟩

def cachedRow (ξ a : L) (N K : ℕ) (ps : List (List L))
    (solve : List L → Request w → Run L) : Run (List L) :=
  let t := tabulate (sample ξ a ps solve) (List.range N)
  let arr := t.val.toArray
  let r := tabulate (fun i => cachedOne ξ a N i arr) (List.range (K+1))
  ⟨r.val,t.cost+8*N+r.cost+4*(K+1)+10⟩

theorem cachedRow_eq (hξ : ξ ≠ 0) (sep : Geometric.Separated ξ N) (hk : K < N) :
    (cachedRow ξ a N K (tabulate init (slots d).list).val solve).val =
      (row ξ a N K init solve).val := by
  simp only [cachedRow,row,tabulate_val]
  apply List.map_congr_left
  intro i hi
  simp only [cachedOne,one]
  congr 1
  apply read_ext hξ sep ((List.mem_range.mp hi).trans_le hk)
  intro j hj
  simp [lookup,List.getElem?_range hj]

def cacheWork (d K N C : ℕ) :=
  2+N*(sampleWork d K C+6)+8*N+(2+(K+1)*(64*N+20+6))+4*(K+1)+10

theorem cache_cost {C : ℕ} (hk : K < N) (safe : Safe ξ a N init)
    (hl : ∀ i, (init i).val.length ≤ K+2)
    (hc : ∀ b : EdgeSlot d → L, (∀ i, b i ≠ 0) →
      ∀ req, (solve ((slots d).list.map b) req).cost ≤ C) :
    (cachedRow ξ a N K (tabulate init (slots d).list).val solve).cost ≤ cacheWork d K N C := by
  let ps := (tabulate init (slots d).list).val
  have hp : ∀ p ∈ ps, p.length ≤ K+2 := by
    unfold ps
    rw [tabulate_val]
    intro p h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact hl i
  have hs (j : ℕ) (hj : j ∈ List.range N) : (sample ξ a ps solve j).cost ≤ sampleWork d K C := by
    have h := replies_cost ps (queryOrder w).list solve (point ξ a j) hp
      (C := C) (by
        intro r _
        unfold ps
        rw [tabulate_val init,vector_val]
        exact hc _ (safe j (List.mem_range.mp hj)) r)
    have he : ps.length = edgeSlots d := by
      simp only [ps,tabulate_val,List.length_map,Order.length,edge_slot_count]
    rw [he,Order.length] at h
    have hq := Nat.mul_le_mul_right (C+6) (requests w)
    unfold sample sampleWork
    dsimp only
    omega
  have ho (xs : Array L) (i : ℕ) (hi : i ∈ List.range (K+1)) :
      (cachedOne ξ a N i xs).cost ≤ 64*N+20 := by
    have h := Geometric.read_cost ξ ((List.mem_range.mp hi).trans_le hk) (lookup xs)
    simp only [lookup,sum_const,card_range,smul_eq_mul] at h
    unfold cachedOne
    dsimp only
    omega
  have hx := tabulate_cost _ _ hs
  have hy := tabulate_cost _ _ (ho (tabulate (sample ξ a ps solve) (List.range N)).val.toArray)
  rw [List.length_range] at hx hy
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right hx _) hy) _) _

variable [DecidableEq L]

def scannedRow (ξ : L) (N K : ℕ) (pool : List L) (init : EdgeSlot d → Run (List L))
    (solve : List L → Request w → Run L) : Run (List L) :=
  let p := tabulate init (slots d).list
  let a := shiftScan ξ N p.val pool
  let r := cachedRow ξ (a.val.getD 0) N K p.val solve
  ⟨r.val,p.cost + a.cost + r.cost + 9⟩

def scanRowWork (d K N P A C : ℕ) :=
  (2+edgeSlots d*(A+6)) + shiftWork d K N P + cacheWork d K N C + 9

theorem scannedRow_spec (pool : List L) (hn : pool.Nodup)
    (hs : N*((K+1)*edgeSlots d)+2 ≤ pool.length)
    (hξ : ξ ≠ 0) (sep : Geometric.Separated ξ N) (hk : K < N)
    (hu : ∀ i, input init i ≠ 0) (hd : ∀ i, (input init i).natDegree ≤ K+1)
    {A C : ℕ} (hi : ∀ i, (init i).cost ≤ A) (hl : ∀ i, (init i).val.length ≤ K+2)
    (hc : ∀ b : EdgeSlot d → L, (∀ i, b i ≠ 0) →
      ∀ req, (solve ((slots d).list.map b) req).cost ≤ C) :
    (scannedRow ξ N K pool init solve).val =
      (row ξ ((chooseShift ξ init N pool).getD 0) N K init solve).val ∧
    (scannedRow ξ N K pool init solve).cost ≤ scanRowWork d K N pool.length A C := by
  have hp := tabulate_cost init (slots d).list (fun i _ => hi i)
  rw [Order.length,edge_slot_count] at hp
  obtain ⟨he,hw⟩ := shift_spec ξ N pool init hl
  obtain ⟨s,ha,_,hg⟩ := chooseShift_spec ξ init pool hn hs hξ hu hd
  simp only [scannedRow,he,ha,Option.getD_some]
  exact ⟨cachedRow_eq init solve hξ sep hk,Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add hp hw) (cache_cost init solve hk hg hl hc)) _⟩

end ECSolve.Integration
