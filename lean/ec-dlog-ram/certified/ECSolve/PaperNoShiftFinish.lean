import ECSolve.PaperNoShiftTable

namespace ECSolve.NoShift
open Integration
open Expand Expand.Dense TraceRead ECIdentity ECIdentity.Digits Degree
open TraceRead.Dense (decode)
open ECIdentity.Reassembly (Encoding)
open ECIdentity.Uniqueness (cut)
attribute [local instance] Pullback.colOrder

variable (F : Primary.Presentation) {B d k : ℕ} {w : Word B d}
    {v : Pullback.Forms B d} {hd : 0 < d} {h : Col d → ℕ} {T : Family.Data (Col d) F.K}

open ECSolve.Cubic

def count (B d K : ℕ) := Integration.nodes B d K + degree d K

def prepared (K : ℕ) (init : Signs d → EdgeSlot d → Run (List F.K))
    (solve : List F.K → Request w → Run F.K) : Run (List (Signs d × List F.K)) :=
  let N := count B d K
  let p := poolRun F (N+2)
  let r := NoShift.table N K p.val init solve
  ⟨r.val,p.cost+(signedOrder d).cost+r.cost+30⟩

def totalWork (D B d K A C : ℕ) :=
  let N := count B d K
  let P := N+2
  poolWork D P + orderWork d + NoShift.tableWork d K N A C + 30


theorem cubic_bound {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding F.K)
    (c : Edge.Label d → F.Kˣ) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (u : Word B d)
    (hf : Degree.System.Recoverable T.y₀ T.Y k (Edge.prefixList (data T c) w v 0 u))
    {U : Col d → Bool → List F.K} {init : Signs d → EdgeSlot d → Run (List F.K)}
    (solve : List F.K → Request w → Run F.K)
    (hU : ∀ i b, cut F.K (2*k) (decode (U i b) : PowerSeries F.K) = cut F.K (2*k) (T.Y i b))
    (hinit : ∀ ε i, decode (init ε i).val = orderedSlots (T.path ε) (T.seed ε) c (2*k) i)
    (hsolve : ∀ b : EdgeSlot d → F.K, (∀ i, b i ≠ 0) → ∀ req,
      (solve ((slots d).list.map b) req).val = explicitReply run E v (2*k) u b req)
    (hq : count B d (2*k)+2 ≤ F.q)
    {A C : ℕ} (hi : ∀ ε i, (init ε i).cost ≤ A)
    (hlen : ∀ ε i, (init ε i).val.length ≤ 2*k+2)
    (hc : ∀ b : EdgeSlot d → F.K, (∀ i, b i ≠ 0) →
      ∀ req, (solve ((slots d).list.map b) req).cost ≤ C)
    (e : Address (Option (Degree.System.Col (Col d) k))) :
    (Cubic.finish (Columns.indices d) e T.y₀ U (prepared F (2*k) init solve)).val =
      Edge.prefixList (values T.F c) w v 0 u ∧
    (Cubic.finish (Columns.indices d) e T.y₀ U (prepared F (2*k) init solve)).cost ≤
      Cubic.work (3*d-1) k (totalWork F.degree B d (2*k) A C) (2^(3*d-1)) := by
  have hs : Project.Layout (Columns.indices d) := ⟨Columns.indices_nodup d,Columns.mem_indices⟩
  let N := count B d (2*k)
  let P := N+2
  have hn : (2*k+1)*edgeDegree B d (2*k)+degree d (2*k) < N :=
    Nat.add_lt_add_right (Nat.lt_succ_of_le (le_max_right _ _)) _
  have hk : degree d (2*k)+2*k < N := by
    rw [add_comm]
    exact Nat.add_lt_add_right (Nat.lt_succ_of_le (le_max_left _ _)) _
  have hg := NoShift.table_spec hr E c hB hv u (F.pool_distinct hq) hf solve hU hinit hsolve
    (F.pool_length P).ge hn hk hi hlen hc
  have hz : (prepared F (2*k) init solve).cost ≤ totalWork F.degree B d (2*k) A C := by
    have ht := hg.2
    simp only [prepared,(pool_spec F _).1]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (pool_spec F P).2 (order_spec d).2) ht) _
  have hx := Cubic.finish_spec hs e T.y₀ U (prepared F (2*k) init solve) hz
  have ht : (prepared F (2*k) init solve).val.length = 2^(3*d-1) := by
    simp only [prepared,NoShift.table,tabulate_val,List.length_map,
      Project.branches_length,Columns.indices_length]
  refine ⟨hx.1.trans ?_,?_⟩
  · simp only [prepared,(pool_spec F _).1]
    exact hg.1
  · have hu := hx.2
    rw [ht,Columns.indices_length] at hu
    exact hu

end ECSolve.NoShift
