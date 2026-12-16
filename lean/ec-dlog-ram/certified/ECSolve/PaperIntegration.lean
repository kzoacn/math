import ECSolve.PaperReadout
import ECSolve.DegreeBoxes

/-! Charged single-coefficient prefix readout using the existing slot
and scalar query interfaces. A common multiplicative shift avoids zeros. -/
namespace ECSolve.Integration
open Polynomial Expand Expand.Dense TraceRead Finset ECIdentity ECIdentity.Digits
open TraceRead.Dense (decode)
open ECIdentity.Reassembly (Encoding)
attribute [local instance] Pullback.colOrder
variable {L : Type*} [Field L] {B d K N : ℕ} {w : Word B d}

def point (ξ a : L) (j : ℕ) := a * Geometric.node ξ j

def sample (ξ a : L) (ps : List (List L)) (solve : List L → Request w → Run L)
    (j : ℕ) : Run L :=
  let t := replies ps (queryOrder w).list solve (point ξ a j)
  ⟨t.val,t.cost + 6⟩

def one (ξ a : L) (N i : ℕ) (ps : List (List L))
    (solve : List L → Request w → Run L) : Run L :=
  let t := Geometric.read ξ N i (sample ξ a ps solve)
  ⟨t.val / a^i,t.cost + 5⟩

def row (ξ a : L) (N K : ℕ) (init : EdgeSlot d → Run (List L))
    (solve : List L → Request w → Run L) : Run (List L) :=
  let p := tabulate init (slots d).list
  let t := tabulate (fun i => one ξ a N i p.val solve) (List.range (K+1))
  ⟨t.val,p.cost+t.cost+4*(K+1)+6⟩

def Safe (ξ a : L) (N : ℕ) (init : EdgeSlot d → Run (List L)) : Prop :=
  ∀ j < N, ∀ i, scalar (input init) (point ξ a j) i ≠ 0

variable {ξ a : L} {v : Pullback.Forms B d} {hd : 0 < d} {h : Col d → ℕ}
    {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding L)
    {z : Col d → L} {o : Col d} (P : Chart.Path z o) (hs : Chart.Seeds z o)
    (c : Edge.Label d → Lˣ) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (u : Word B d) (init : EdgeSlot d → Run (List L))
    (solve : List L → Request w → Run L)

include hr hB in
theorem one_eq (hinit : ∀ i, decode (init i).val = orderedSlots P hs c K i)
    (hsolve : ∀ b : EdgeSlot d → L, (∀ i, b i ≠ 0) → ∀ req,
      (solve ((slots d).list.map b) req).val = explicitReply run E v K u b req)
    (hξ : ξ ≠ 0) (ha : a ≠ 0) (sep : Geometric.Separated ξ N) (safe : Safe ξ a N init)
    (hn : (K+1)*edgeDegree B d K < N) {i : ℕ} (hi : i < N) :
    (one ξ a N i (tabulate init (slots d).list).val solve).val =
      (orderedPoly P hs c hv K u).coeff i := by
  let p := orderedPoly P hs c hv K u
  have hp : (p.comp (C a * X)).degree < N := by
    apply lt_of_le_of_lt degree_le_natDegree
    rw [Nat.cast_lt,natDegree_comp,natDegree_C_mul_X a ha,mul_one]
    exact (ordered_degree P hs c hv hB K u).trans_lt hn
  have he : input init = orderedSlots P hs c K := funext hinit
  unfold one
  dsimp only
  rw [Geometric.read_correct ξ sep hξ hi _ hp, comp_C_mul_X_coeff,
    mul_div_cancel_right₀ _ (pow_ne_zero i ha)]
  · intro j hj
    have hg := safe j hj
    rw [he] at hg
    simp only [sample,tabulate_val,replies_val,eval_comp,eval_mul,eval_C,eval_X]
    change (∑ req, (solve ((slots d).list.map (scalar (input init) (point ξ a j))) req).val) =
      (orderedPoly P hs c hv K u).eval (point ξ a j)
    rw [he,ordered_eval P hs c hv hr E hB K u hg]
    exact sum_congr rfl fun req _ => hsolve _ hg req

theorem coeff_at (xs : List L) (i : ℕ) (hi : i < xs.length) :
    (decode xs).coeff i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact TraceRead.Dense.coeff_cons_zero x xs
    | succ i => exact (TraceRead.Dense.coeff_cons_succ x xs i).trans (ih i (Nat.lt_of_succ_lt_succ hi))

include hr hB hv in
theorem row_eq (hinit : ∀ i, decode (init i).val = orderedSlots P hs c K i)
    (hsolve : ∀ b : EdgeSlot d → L, (∀ i, b i ≠ 0) → ∀ req,
      (solve ((slots d).list.map b) req).val = explicitReply run E v K u b req)
    (hξ : ξ ≠ 0) (ha : a ≠ 0) (sep : Geometric.Separated ξ N) (safe : Safe ξ a N init)
    (hn : (K+1)*edgeDegree B d K < N) (hk : K < N) :
    decode (row ξ a N K init solve).val =
      PowerSeries.trunc (K+1) (Edge.prefixList (pathValues P hs (liftUnits c)) w v 0 u) := by
  rw [← (Flatten.cut_iff_trunc _ _ _).mp (ordered_cut P hs c hv hB K u)]
  ext i
  simp only [row,tabulate_val,PowerSeries.coeff_trunc,coeff_coe]
  split
  next hlt =>
    rw [coeff_at _ _ (by simpa using hlt),List.getElem_map,List.getElem_range]
    simpa only [tabulate_val] using one_eq hr E P hs c hB hv u init solve hinit hsolve
      hξ ha sep safe hn (hlt.trans_le hk)
  next hge => exact TraceRead.Dense.coeff_vanish _ _ (by simpa using hge)

def sampleWork (d K C : ℕ) := 15 + edgeSlots d*(7*(K+2)+8) + 2*d^2*4^d*(C+6)
def rowWork (d K N A C : ℕ) :=
  2+edgeSlots d*(A+6) + (2+(K+1)*(60*N+20+N*sampleWork d K C + 6)) + 4*(K+1)+6

theorem row_cost {A C : ℕ} (hk : K < N) (safe : Safe ξ a N init)
    (hi : ∀ i, (init i).cost ≤ A) (hl : ∀ i, (init i).val.length ≤ K+2)
    (hc : ∀ b : EdgeSlot d → L, (∀ i, b i ≠ 0) →
      ∀ req, (solve ((slots d).list.map b) req).cost ≤ C) :
    (row ξ a N K init solve).cost ≤ rowWork d K N A C := by
  let ps := (tabulate init (slots d).list).val
  have hp : ∀ p ∈ ps, p.length ≤ K+2 := by
    unfold ps
    rw [tabulate_val]
    intro p h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact hl i
  have hs (j : ℕ) (hj : j < N) : (sample ξ a ps solve j).cost ≤ sampleWork d K C := by
    have h := replies_cost ps (queryOrder w).list solve (point ξ a j) hp
      (C := C) (by
        intro r _
        unfold ps
        rw [tabulate_val init,vector_val]
        exact hc _ (safe j hj) r)
    have he : ps.length = edgeSlots d := by
      simp only [ps,tabulate_val,List.length_map,Order.length,edge_slot_count]
    rw [he,Order.length] at h
    have hq := Nat.mul_le_mul_right (C+6) (requests w)
    unfold sample sampleWork
    dsimp only
    omega
  have ho (i : ℕ) (hi : i ∈ List.range (K+1)) :
      (one ξ a N i ps solve).cost ≤ 60*N+20+N*sampleWork d K C := by
    have h := Geometric.read_cost ξ ((List.mem_range.mp hi).trans_le hk) (sample ξ a ps solve)
    have hh := sum_le_sum (s := range N) (fun j hj => hs j (mem_range.mp hj))
    rw [sum_const,card_range,smul_eq_mul] at hh
    unfold one
    dsimp only
    omega
  have hx := tabulate_cost init (slots d).list (fun i _ => hi i)
  have hy := tabulate_cost _ _ ho
  rw [List.length_range] at hy
  rw [Order.length,edge_slot_count] at hx
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hx hy) _) _

end ECSolve.Integration
