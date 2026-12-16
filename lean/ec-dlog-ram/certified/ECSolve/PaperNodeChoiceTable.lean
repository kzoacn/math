import ECSolve.PaperNodeChoice
import ECSolve.PaperCubicFinish

/-! Instrumented prefix table for the cached degree reconstruction. The
counter stops at the table boundary before the final linear solve. -/
namespace ECSolve.NodeChoice
open Integration
open Expand Expand.Dense TraceRead ECIdentity ECIdentity.Digits Degree
open TraceRead.Dense (decode)
open ECIdentity.Reassembly (Encoding)
open ECIdentity.Uniqueness (cut)
attribute [local instance] Pullback.colOrder
variable {L : Type*} [Field L] [DecidableEq L] {B d N k : ℕ} {w : Word B d}
    {v : Pullback.Forms B d} {hd : 0 < d} {h : Col d → ℕ} {T : Family.Data (Col d) L}

def table (N K : ℕ) (pool : List L) (init : Signs d → EdgeSlot d → Run (List L))
    (solve : List L → Request w → Run L) : Run (List (Signs d × List L)) :=
  let g := choose N pool
  let r := tabulate (fun ε =>
    let row := scannedRow g.val N K pool (init ε) solve
    ⟨(ε,row.val),row.cost + 4⟩) (Project.branches (Columns.indices d))
  ⟨r.val,g.cost+r.cost+6⟩

def tableWork (d K N P A C : ℕ) :=
  work N+(2+2^(Columns.indices d).length*(scanRowWork d K N P A C+4+6))+6

theorem table_spec {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding L)
    (c : Edge.Label d → Lˣ) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (u : Word B d) {pool : List L} (hp : pool.Nodup)
    (hf : Degree.System.Recoverable T.y₀ T.Y k (Edge.prefixList (data T c) w v 0 u))
    {U : Col d → Bool → List L} {init : Signs d → EdgeSlot d → Run (List L)}
    (solve : List L → Request w → Run L)
    (hU : ∀ i b, cut L (2*k) (decode (U i b) : PowerSeries L) = cut L (2*k) (T.Y i b))
    (hinit : ∀ ε i, decode (init ε i).val = orderedSlots (T.path ε) (T.seed ε) c (2*k) i)
    (hsolve : ∀ b : EdgeSlot d → L, (∀ i, b i ≠ 0) → ∀ req,
      (solve ((slots d).list.map b) req).val = explicitReply run E v (2*k) u b req)
    (hl : N+2 ≤ pool.length) (hs : N*((2*k+1)*edgeSlots d)+2 ≤ pool.length)
    (hn : (2*k+1)*edgeDegree B d (2*k) < N) (hk : 2*k < N)
    {A C : ℕ} (hi : ∀ ε i, (init ε i).cost ≤ A)
    (hlen : ∀ ε i, (init ε i).val.length ≤ 2*k+2)
    (hc : ∀ b : EdgeSlot d → L, (∀ i, b i ≠ 0) →
      ∀ req, (solve ((slots d).list.map b) req).cost ≤ C) :
    Degree.System.evaluate (Columns.indices d) k T.y₀ U
      (Degree.System.fetch (table N (2*k) pool init solve).val) =
      Edge.prefixList (values T.F c) w v 0 u ∧
    (table N (2*k) pool init solve).cost ≤ tableWork d (2*k) N pool.length A C := by
  let ξ := (choose N pool).val
  obtain ⟨hξ,sep,hgc⟩ := choose_spec pool hp hl
  change ξ ≠ 0 at hξ
  change Geometric.Separated ξ N at sep
  let a := fun ε => (chooseShift ξ (init ε) N pool).getD 0
  have aux (ε : Signs d) :
      Safe ξ (a ε) N (init ε) ∧ a ε ≠ 0 ∧
      (scannedRow ξ N (2*k) pool (init ε) solve).val =
        (row ξ (a ε) N (2*k) (init ε) solve).val ∧
      (scannedRow ξ N (2*k) pool (init ε) solve).cost ≤
        scanRowWork d (2*k) N pool.length A C := by
    have h₁ : ∀ i, input (init ε) i ≠ 0 := by
      intro i
      change decode (init ε i).val ≠ 0
      rw [hinit]
      exact guard_ne_zero _ _
    have h₂ : ∀ i, (input (init ε) i).natDegree ≤ 2*k+1 := by
      intro i
      change (decode (init ε i).val).natDegree ≤ _
      rw [hinit]
      exact guard_degree _ _
    obtain ⟨x,hx,ha,hg⟩ := chooseShift_spec ξ (init ε) pool hp hs hξ h₁ h₂
    refine ⟨?_,?_,scannedRow_spec (init ε) solve pool hp hs hξ sep hk h₁ h₂
      (hi ε) (hlen ε) hc⟩
    · simpa only [a,hx,Option.getD_some] using hg
    · simpa only [a,hx,Option.getD_some] using ha
  unfold table
  dsimp only

  constructor
  · refine Eq.trans (Degree.System.evaluate_correct (colLayout d) T.valid hf hU ?_)
      ((dest_maps T c).prefixList hB v 0 u)
    intro ε
    have he' : (Edge.prefixList (data T c) w v 0 u).2 ε =
        Edge.prefixList (pathData T c ε) w v 0 u :=
      (branch_maps T c ε).prefixList hB v 0 u
    rw [tabulate_val]
    have hm : ε ∈ Project.branches (Columns.indices d) :=
      List.mem_toFinset.mp (by rw [(colLayout d).branches_set]; exact Finset.mem_univ _)
    erw [Degree.System.fetch_tabulate
      (fun e => (scannedRow (choose N pool).val N (2*k) pool (init e) solve).val) hm,
      (aux ε).2.2.1,he',row_eq hr E (T.path ε) (T.seed ε) c hB hv u _ _ (hinit ε)
        hsolve hξ (aux ε).2.1 sep (aux ε).1 hn hk,Flatten.cut_iff_trunc]
    exact PowerSeries.trunc_trunc_of_le _ le_rfl
  · unfold tableWork
    rw [← Project.branches_length]
    apply Nat.add_le_add_right
    apply Nat.add_le_add hgc
    apply tabulate_cost
    intro ε _
    exact Nat.add_le_add_right (aux ε).2.2.2 _

end ECSolve.NodeChoice
