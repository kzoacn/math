import ECSolve.PaperIntegrationBoxes

/-! Deterministic common shift for every node of a geometric row. -/
namespace ECSolve.Integration
open Polynomial Expand Expand.Dense TraceRead Finset ECIdentity ECIdentity.Digits
open TraceRead.Dense (decode)
attribute [local instance] Pullback.colOrder
variable {L : Type*} [Field L] [DecidableEq L] {d N K : ℕ}
    (ξ : L) (init : EdgeSlot d → Run (List L))

def check (ξ : L) (N : ℕ) (ps : List (List L)) (a : L) :=
  decide (a ≠ 0) && (List.range N).all fun j =>
    decide ((test (point ξ a j) ps).val ≠ 0)

def chooseShift (N : ℕ) (pool : List L) :=
  pool.find? (check ξ N (tabulate init (slots d).list).val)

theorem check_iff (a : L) :
    check ξ N (tabulate init (slots d).list).val a = true ↔ a ≠ 0 ∧ Safe ξ a N init := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    test_val,tabulate_val,List.map_map]
  change (a ≠ 0 ∧ ∀ j < N, ((slots d).list.map
    (scalar (input init) (point ξ a j))).prod ≠ 0) ↔ _
  simp only [Order.product,prod_ne_zero_iff,mem_univ,forall_const,Safe]

theorem chooseShift_spec (pool : List L) (hn : pool.Nodup)
    (hl : N*((K+1)*edgeSlots d)+2 ≤ pool.length)
    (hξ : ξ ≠ 0) (hu : ∀ i, input init i ≠ 0)
    (hd : ∀ i, (input init i).natDegree ≤ K+1) :
    ∃ a, chooseShift ξ init N pool = some a ∧ a ≠ 0 ∧ Safe ξ a N init := by
  unfold chooseShift
  cases he : pool.find? _ with
  | some a => exact ⟨a,rfl,(check_iff ξ init a).mp (List.find?_some he)⟩
  | none =>
    let Q := ∏ i, input init i
    have hq : Q ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hu i
    have hdeg : Q.natDegree ≤ (K+1)*edgeSlots d := by
      apply (natDegree_prod_le _ _).trans
      apply (sum_le_sum (fun i _ => hd i)).trans
      rw [sum_const,card_univ,edge_slot_count,smul_eq_mul,mul_comm]
    let R := fun j => Q.comp (C (Geometric.node ξ j) * X)
    have hnode (j : ℕ) : Geometric.node ξ j ≠ 0 := inv_ne_zero (pow_ne_zero _ hξ)
    have hr (j : ℕ) : R j ≠ 0 := by
      intro h
      have hh := congrArg (fun p : L[X] => p.coeff Q.natDegree) h
      simp only [R,comp_C_mul_X_coeff,coeff_zero,coeff_natDegree] at hh
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr hq) (pow_ne_zero _ (hnode j)) hh
    let P := X * ∏ j ∈ range N, R j
    have hp : P ≠ 0 := mul_ne_zero X_ne_zero (prod_ne_zero_iff.mpr fun j _ => hr j)
    have hle : P.natDegree ≤ 1 + N*((K+1)*edgeSlots d) := by
      refine natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le ?_)
      apply (natDegree_prod_le _ _).trans
      rw [← card_range N,← smul_eq_mul,← sum_const,card_range]
      apply sum_le_sum
      intro j _
      unfold R; rw [natDegree_comp,natDegree_C_mul_X _ (hnode j),mul_one]
      exact hdeg
    exfalso
    apply hp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P pool.toFinset _ (by
      rw [List.toFinset_card_of_nodup hn]; omega)
    intro a ha
    by_contra hne
    apply List.find?_eq_none.mp he a (List.mem_toFinset.mp ha)
    rw [check_iff]
    simp only [P,eval_mul,eval_X,eval_prod] at hne
    refine ⟨left_ne_zero_of_mul hne,fun j hj i => ?_⟩
    have hh := prod_ne_zero_iff.mp (right_ne_zero_of_mul hne) j (mem_range.mpr hj)
    simp only [R,eval_comp,eval_mul,eval_C,eval_X,Q,eval_prod] at hh
    unfold scalar point
    rw [mul_comm]
    exact prod_ne_zero_iff.mp hh i (mem_univ _)

end ECSolve.Integration

namespace ECSolve.Degree
open ECIdentity ECIdentity.Digits
open ECIdentity.Reassembly (Encoding)
open ECIdentity.Uniqueness (cut)
open ECSolve.TraceRead (Run)
open ECSolve.TraceRead.Dense (decode)
attribute [local instance] Pullback.colOrder
variable {K : Type*} [Field K] [DecidableEq K] {B d k N : ℕ} {w : Word B d}
    {v : Pullback.Forms B d} {hd : 0 < d} {h : Col d → ℕ} {T : Family.Data (Col d) K}

def scannedBoxes (run : Scalar.Solver) (E : Encoding K) (w : Word B d)
    (v : Pullback.Forms B d) (u : Word B d) (k N : ℕ) (pool : List K)
    (y : Col d → K) (U : Col d → Bool → List K)
    (init : Signs d → Expand.EdgeSlot d → Run (List K)) : K :=
  let ξ := (pool.find? (Geometric.test N)).getD 0
  geometricBoxes run E w v u k N ξ
    (fun ε => (Integration.chooseShift ξ (init ε) N pool).getD 0) y U init

theorem scannedBoxes_correct {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding K)
    (c : Edge.Label d → Kˣ) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (u : Word B d) {pool : List K} (hp : pool.Nodup)
    (hf : System.Recoverable T.y₀ T.Y k (Edge.prefixList (data T c) w v 0 u))
    {U : Col d → Bool → List K} {init : Signs d → Expand.EdgeSlot d → Run (List K)}
    (hU : ∀ i b, cut K (2*k) (decode (U i b) : PowerSeries K) = cut K (2*k) (T.Y i b))
    (hinit : ∀ ε i, decode (init ε i).val =
      Expand.orderedSlots (T.path ε) (T.seed ε) c (2*k) i)
    (hl : N^2+2 ≤ pool.length) (hs : N*((2*k+1)*Expand.edgeSlots d)+2 ≤ pool.length)
    (hn : (2*k+1)*Expand.edgeDegree B d (2*k) < N) (hk : 2*k < N) :
    scannedBoxes run E w v u k N pool T.y₀ U init =
      Edge.prefixList (values T.F c) w v 0 u := by
  obtain ⟨ξ,he,hξ,sep⟩ := Geometric.find_node pool hp hl
  let a := fun ε => (Integration.chooseShift ξ (init ε) N pool).getD 0
  have safe (ε) : a ε ≠ 0 ∧ Integration.Safe ξ (a ε) N (init ε) := by
    have h₁ : ∀ i, Expand.Dense.input (init ε) i ≠ 0 := by
      intro i
      change decode (init ε i).val ≠ 0
      rw [hinit]
      exact Expand.guard_ne_zero _ _
    have h₂ : ∀ i, (Expand.Dense.input (init ε) i).natDegree ≤ 2*k+1 := by
      intro i
      change (decode (init ε i).val).natDegree ≤ _
      rw [hinit]
      exact Expand.guard_degree _ _
    obtain ⟨x,hx,ha,hg⟩ := Integration.chooseShift_spec ξ (init ε) pool hp hs hξ h₁ h₂
    simpa only [a,hx,Option.getD_some] using And.intro ha hg
  unfold scannedBoxes
  rw [he]
  exact geometricBoxes_correct hr E c hB hv u hf hU hinit hξ
    (fun ε => (safe ε).1) sep (fun ε => (safe ε).2) hn hk

end ECSolve.Degree
