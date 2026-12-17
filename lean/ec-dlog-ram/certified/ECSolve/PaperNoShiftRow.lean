import ECSolve.PaperNoShiftRead

namespace ECSolve.NoShift
open Polynomial Finset TraceRead Expand Expand.Dense ECIdentity ECIdentity.Digits
open TraceRead.Dense (decode)
open ECIdentity.Reassembly (Encoding)
attribute [local instance] Pullback.colOrder

variable {L : Type*} [Field L] [DecidableEq L] {B d N K : ℕ} {w : Word B d} {ξ : L}

def degree (d K : ℕ) := (K+1)*edgeSlots d

def sample (ξ : L) (ps : List (List L)) (solve : List L → Request w → Run L)
    (j : ℕ) : Run (L × L) :=
  let x := Geometric.node ξ j
  let t := test x ps
  if t.val = 0 then ⟨(0,0),t.cost+10⟩ else
    let r := replies ps (queryOrder w).list solve x
    ⟨(t.val,r.val*t.val),t.cost+10+r.cost⟩

def row (ξ : L) (N K : ℕ) (init : EdgeSlot d → Run (List L))
    (solve : List L → Request w → Run L) : Run (List L) :=
  let p := tabulate init (slots d).list
  let t := recover ξ N (degree d K) K (sample ξ p.val solve)
  ⟨t.val,p.cost+t.cost+6⟩

variable (init : EdgeSlot d → Run (List L)) (solve : List L → Request w → Run L)

omit [DecidableEq L] in
theorem mask_eval (x : L) :
    (test x (tabulate init (slots d).list).val).val =
      (∏ i, input init i).eval x := by
  simp only [test_val,tabulate_val,List.map_map,eval_prod]
  exact (slots d).product (scalar (input init) x)

omit [DecidableEq L] in
theorem live {x : L} (h : (test x (tabulate init (slots d).list).val).val ≠ 0) :
    ∀ i, scalar (input init) x i ≠ 0 := by
  rw [mask_eval,eval_prod] at h
  exact fun i => prod_ne_zero_iff.mp h i (mem_univ _)

def sampleWork (d K C : ℕ) :=
  2+edgeSlots d*(7*(K+2)+8)+10+Integration.sampleWork d K C

def rowWork (d K N A C : ℕ) :=
  2+edgeSlots d*(A+6)+work N (degree d K) K (sampleWork d K C)+6

theorem row_cost {A C : ℕ} (hl : degree d K+K < N)
    (hi : ∀ i, (init i).cost ≤ A) (hlen : ∀ i, (init i).val.length ≤ K+2)
    (hc : ∀ b : EdgeSlot d → L, (∀ i, b i ≠ 0) →
      ∀ req, (solve ((slots d).list.map b) req).cost ≤ C) :
    (row ξ N K init solve).cost ≤ rowWork d K N A C := by
  let ps := (tabulate init (slots d).list).val
  have hp : ∀ p ∈ ps, p.length ≤ K+2 := by
    unfold ps
    rw [tabulate_val]
    intro p h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact hlen i
  have he : ps.length = edgeSlots d := by
    simp only [ps,tabulate_val,List.length_map,Order.length,edge_slot_count]
  have hs (j : ℕ) (_ : j < N) : (sample ξ ps solve j).cost ≤ sampleWork d K C := by
    let x := Geometric.node ξ j
    have ht := test_cost x ps hp
    rw [he] at ht
    unfold sample sampleWork
    dsimp only
    split
    · exact (Nat.add_le_add_right ht _).trans (Nat.le_add_right _ _)
    next hn =>
      have h := replies_cost ps (queryOrder w).list solve x hp (C := C) (by
        intro r _
        unfold ps
        rw [tabulate_val init,vector_val]
        exact hc _ (live init hn) r)
      rw [he,Order.length] at h
      have hq := Nat.mul_le_mul_right (C+6) (requests w)
      apply Nat.add_le_add (Nat.add_le_add_right ht _)
      unfold Integration.sampleWork
      unfold x at h
      omega
  have hp' := tabulate_cost init (slots d).list (fun i _ => hi i)
  rw [Order.length,edge_slot_count] at hp'
  exact Nat.add_le_add_right (Nat.add_le_add hp' (recover_cost hl _ hs)) _

variable {v : Pullback.Forms B d} {hd : 0 < d} {h : Col d → ℕ}
    {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding L)
    {z : Col d → L} {o : Col d} (P : Chart.Path z o) (hs : Chart.Seeds z o)
    (c : Edge.Label d → Lˣ) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (u : Word B d)

include hr hB hv in
theorem row_eq (hinit : ∀ i, decode (init i).val = orderedSlots P hs c K i)
    (hsolve : ∀ b : EdgeSlot d → L, (∀ i, b i ≠ 0) → ∀ req,
      (solve ((slots d).list.map b) req).val = explicitReply run E v K u b req)
    (hξ : ξ ≠ 0) (sep : Geometric.Separated ξ N)
    (hn : (K+1)*edgeDegree B d K+degree d K < N) (hk : degree d K+K < N) :
    decode (row ξ N K init solve).val =
      PowerSeries.trunc (K+1) (Edge.prefixList (pathValues P hs (liftUnits c)) w v 0 u) := by
  let Q := ∏ i, input init i
  let p := orderedPoly P hs c hv K u
  have he : input init = orderedSlots P hs c K := funext hinit
  have hQ : Q ≠ 0 := prod_ne_zero_iff.mpr fun i _ => by rw [he]; exact guard_ne_zero _ _
  have hD : Q.natDegree ≤ degree d K := by
    apply (natDegree_prod_le _ _).trans
    apply (sum_le_sum (g := fun _ => K+1) fun i _ => by rw [he]; exact guard_degree _ _).trans
    rw [sum_const,card_univ,edge_slot_count,smul_eq_mul,mul_comm]
    rfl
  have hp : p.natDegree + degree d K < N :=
    (Nat.add_le_add_right (ordered_degree P hs c hv hB K u) _).trans_lt hn
  have ht (j : ℕ) (_ : j < N) :
      (sample ξ (tabulate init (slots d).list).val solve j).val =
        (Q.eval (Geometric.node ξ j),(p*Q).eval (Geometric.node ξ j)) := by
    rw [eval_mul]
    unfold sample
    dsimp only
    split
    next hz =>
      rw [mask_eval] at hz
      change Q.eval (Geometric.node ξ j) = 0 at hz
      rw [hz,mul_zero]
    next hz =>
      have hg := live init hz
      rw [he] at hg
      simp only [mask_eval]
      simp only [tabulate_val,replies_val]
      congr 1
      apply congrArg (· * Q.eval (Geometric.node ξ j))
      change (∑ req, (solve ((slots d).list.map (scalar (input init) (Geometric.node ξ j))) req).val)
        = (orderedPoly P hs c hv K u).eval (Geometric.node ξ j)
      rw [he,ordered_eval P hs c hv hr E hB K u hg]
      exact sum_congr rfl fun req _ => hsolve _ hg req
  unfold row
  dsimp only
  rw [recover_eq hξ sep hk hQ hD hp _ ht,
    ← (Flatten.cut_iff_trunc _ _ _).mp (ordered_cut P hs c hv hB K u)]
  ext i
  simp only [PowerSeries.coeff_trunc,coeff_coe]
  split
  next hlt =>
    rw [Integration.coeff_at _ _ (by simpa using hlt),List.getElem_map,List.getElem_range]
  next hge => exact TraceRead.Dense.coeff_vanish _ _ (by simpa using hge)

end ECSolve.NoShift
