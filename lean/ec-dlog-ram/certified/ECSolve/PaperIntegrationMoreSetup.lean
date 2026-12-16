import ECSolve.PaperIntegrationMore

/-! Explicit RAM setup for the prefix table. The counter includes list
generation and sign updates as closure allocations. Applying an update
chain belongs to the callback or the downstream client. Integer products,
division and reduction are unit operations. Each digit of a pool element
is charged up to the extension degree in multiplications for its power. -/
namespace ECSolve.Integration
open Expand Expand.Dense TraceRead ECIdentity ECIdentity.Digits Degree
open TraceRead.Dense (decode)
open ECIdentity.Reassembly (Encoding)
open ECIdentity.Uniqueness (cut)
attribute [local instance] Pullback.colOrder

def signs {ι : Type*} [DecidableEq ι] : List ι → Run (List (ι → Bool))
  | [] => ⟨[fun _ => false],3⟩
  | i :: is =>
    let r := signs is
    ⟨r.val.flatMap (fun ε => [Function.update ε i true,Function.update ε i false]),
      r.cost + 16*r.val.length + 6⟩

theorem signs_spec {ι : Type*} [DecidableEq ι] (s : List ι) :
    (signs s).val = Project.branches s ∧ (signs s).cost ≤ 22*2^s.length := by
  induction s with
  | nil => exact ⟨rfl,by change 3 ≤ 22*2^0; decide⟩
  | cons i s ih =>
    simp only [signs,ih.1,Project.branches_length,Project.branches,List.length_cons,pow_succ]
    have h : 0 < 2^s.length := by positivity
    exact ⟨trivial,by omega⟩

def signedOrder (d : ℕ) : Run (List (Signs d)) :=
  let r := signs (Columns.indices d)
  ⟨r.val,r.cost+32*d+12⟩

def orderWork (d : ℕ) := 22*2^(3*d-1)+32*d+12

theorem order_spec (d : ℕ) : (signedOrder d).val = Project.branches (Columns.indices d) ∧
    (signedOrder d).cost ≤ orderWork d := by
  obtain ⟨he,hc⟩ := signs_spec (Columns.indices d)
  rw [Columns.indices_length] at hc
  exact ⟨he,Nat.add_le_add_right (Nat.add_le_add_right hc _) _⟩

def indexWork (D : ℕ) := 6+D*(D+10)

def poolRun (F : Primary.Presentation) (P : ℕ) : Run (List F.K) :=
  let t := tabulate (fun i => ⟨F.atIndex i,indexWork F.degree⟩) (List.range P)
  ⟨t.val,t.cost+4*P+5⟩

def poolWork (D P : ℕ) := 2+P*(indexWork D+6)+4*P+5

theorem pool_spec (F : Primary.Presentation) (P : ℕ) :
    (poolRun F P).val = F.pool P ∧ (poolRun F P).cost ≤ poolWork F.degree P := by
  have h := tabulate_cost (fun i => ⟨F.atIndex i,indexWork F.degree⟩) (List.range P)
    (C := indexWork F.degree) (fun _ _ => le_rfl)
  rw [List.length_range] at h
  exact ⟨tabulate_val _ _,Nat.add_le_add_right (Nat.add_le_add_right h _) _⟩

def size (d K N : ℕ) := max (N^2+2) (shiftLimit d K N)
def nodes (B d K : ℕ) := max K ((K+1)*edgeDegree B d K) + 1

variable (F : Primary.Presentation) {B d k : ℕ} {w : Word B d}
    {v : Pullback.Forms B d} {hd : 0 < d} {h : Col d → ℕ} {T : Family.Data (Col d) F.K}

def prepared (K : ℕ) (init : Signs d → EdgeSlot d → Run (List F.K))
    (solve : List F.K → Request w → Run F.K) : Run (List (Signs d × List F.K)) :=
  let N := nodes B d K
  let p := poolRun F (size d K N)
  let s := signedOrder d
  let g := generator N p.val
  let r := tabulate (fun ε =>
    let row := scannedRow (g.val.getD 0) N K p.val (init ε) solve
    ⟨(ε,row.val),row.cost + 4⟩) s.val
  ⟨r.val,p.cost+s.cost+(g.cost+r.cost+6)+30⟩

def totalWork (D B d K A C : ℕ) :=
  let N := nodes B d K
  poolWork D (size d K N) + orderWork d + shortWork d K N A C + 30

theorem prepared_eq (K : ℕ) (init : Signs d → EdgeSlot d → Run (List F.K))
    (solve : List F.K → Request w → Run F.K) :
    let N := nodes B d K
    let P := size d K N
    let t := table N K (F.pool P) init solve
    prepared F K init solve =
      ⟨t.val,(poolRun F P).cost+(signedOrder d).cost+t.cost+30⟩ := by
  simp only [prepared,table,(pool_spec F _).1,(order_spec d).1]

theorem prepared_spec {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding F.K)
    (c : Edge.Label d → F.Kˣ) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (u : Word B d)
    (hf : Degree.System.Recoverable T.y₀ T.Y k (Edge.prefixList (data T c) w v 0 u))
    {U : Col d → Bool → List F.K} {init : Signs d → EdgeSlot d → Run (List F.K)}
    (solve : List F.K → Request w → Run F.K)
    (hU : ∀ i b, cut F.K (2*k) (decode (U i b) : PowerSeries F.K) = cut F.K (2*k) (T.Y i b))
    (hinit : ∀ ε i, decode (init ε i).val = orderedSlots (T.path ε) (T.seed ε) c (2*k) i)
    (hsolve : ∀ b : EdgeSlot d → F.K, (∀ i, b i ≠ 0) → ∀ req,
      (solve ((slots d).list.map b) req).val = explicitReply run E v (2*k) u b req)
    (hq : size d (2*k) (nodes B d (2*k)) ≤ F.q)
    {A C : ℕ} (hi : ∀ ε i, (init ε i).cost ≤ A)
    (hlen : ∀ ε i, (init ε i).val.length ≤ 2*k+2)
    (hc : ∀ b : EdgeSlot d → F.K, (∀ i, b i ≠ 0) →
      ∀ req, (solve ((slots d).list.map b) req).cost ≤ C) :
    Degree.System.evaluate (Columns.indices d) k T.y₀ U
      (Degree.System.fetch (prepared F (2*k) init solve).val) =
      Edge.prefixList (values T.F c) w v 0 u ∧
    (prepared F (2*k) init solve).cost ≤ totalWork F.degree B d (2*k) A C := by
  let N := nodes B d (2*k)
  let P := size d (2*k) N
  have hp := F.pool_distinct hq
  have hl : N^2+2 ≤ (F.pool P).length := by rw [F.pool_length]; exact le_max_left _ _
  have hs : shiftLimit d (2*k) N ≤ (F.pool P).length := by
    rw [F.pool_length]
    exact le_max_right _ _
  have hn : (2*k+1)*edgeDegree B d (2*k) < N := Nat.lt_succ_of_le (le_max_right _ _)
  have hk : 2*k < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hu (ε : Signs d) (i : EdgeSlot d) : input (init ε) i ≠ 0 := by
    change decode (init ε i).val ≠ 0
    rw [hinit]
    exact guard_ne_zero _ _
  have hg (ε : Signs d) (i : EdgeSlot d) : (input (init ε) i).natDegree ≤ 2*k+1 := by
    change (decode (init ε i).val).natDegree ≤ _
    rw [hinit]
    exact guard_degree _ _
  rw [prepared_eq]
  exact ⟨(table_spec hr E c hB hv u hp hf solve hU hinit hsolve hl hs hn hk hi hlen hc).1,
    Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (pool_spec F P).2 (order_spec d).2)
      (table_short hp init solve hl hs hk hu hg hi hlen hc)) _⟩

end ECSolve.Integration
