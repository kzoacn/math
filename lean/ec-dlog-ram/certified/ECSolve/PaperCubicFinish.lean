import ECSolve.PaperCubicCache

namespace ECSolve.Cubic
open TraceRead Project Degree.System Integration.Downstream
variable {ι K : Type*} [DecidableEq ι] [Fintype ι] [Field K] [DecidableEq K]
    {s : List ι} {k : ℕ}

/-- Allow one full key scan per coefficient, including sign and subset
comparisons, one coefficient-list read, and a destination evaluation.
The preparation table is scanned at most once per cached block. -/
def access (d k r n m L : ℕ) :=
  (m+1)*(L+1)*32*(d+1)^2 +
  (r+1)*(n+1)*((m+1)*32*(d+1)^2 + 8*k+3 + destWork d+16)

def work (d k P L : ℕ) :=
  let r := 1+2^d*(2*k+1)
  let n := 2*((k+1)*2^d)
  let m := 2^d*n
  P+(2+m*(cellWork d k+3+6))+(r+2)*rowWork (n+1) (n+1)+outputWork d k+
    access d k r n m L

def finish (s : List ι) (e : Address (Option (Col ι k))) (y : ι → K)
    (U : ι → Bool → List K) (t : Run (List ((ι → Bool) × List K))) : Run K :=
  let rs := rowList s k
  let cs := colList s k
  let m := cache s k U (fetch t.val)
  let x := solve e (cell s y m.val) rhs rs cs
  let z := Project.read s y x.val
  ⟨z.val,t.cost+m.cost+x.cost+z.cost+
    access s.length k rs.length cs.length m.val.length t.val.length⟩

theorem finish_spec (hs : Layout s) (e : Address (Option (Col ι k))) (y : ι → K)
    (U : ι → Bool → List K) (t : Run (List ((ι → Bool) × List K)))
    {P : ℕ} (hp : t.cost ≤ P) :
    (finish s e y U t).val = evaluate s k y U (fetch t.val) ∧
    (finish s e y U t).cost ≤ work s.length k P t.val.length := by
  have hx := solve_spec e (cell s y (cache s k U (fetch t.val)).val) rhs
    (rowList s k) (col_mem hs)
  have hm := cache_cost (k := k) hs U (fetch t.val)
  have hh : (cache s k U (fetch t.val)).val.length = (keys s k).length := by
    simp only [cache,Expand.Dense.tabulate_val,List.length_map]
  have hl : (keys s k).length = 2^s.length*(colList s k).length := by
    rw [keys,List.length_product,branches_length]
  unfold finish
  dsimp only
  constructor
  · rw [hx.1,cell_eq hs]
    rfl
  · unfold work
    dsimp only
    rw [hh,← rowList_length s k,← colList_length s k,← hl]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add hp hm) hx.2) (output_bound hs y _)) _

end ECSolve.Cubic

namespace ECSolve.Integration
open Expand Expand.Dense TraceRead ECIdentity ECIdentity.Digits Degree
open TraceRead.Dense (decode)
open ECIdentity.Reassembly (Encoding)
open ECIdentity.Uniqueness (cut)
attribute [local instance] Pullback.colOrder

variable (F : Primary.Presentation) {B d k : ℕ} {w : Word B d}
    {v : Pullback.Forms B d} {hd : 0 < d} {h : Col d → ℕ} {T : Family.Data (Col d) F.K}

open ECSolve.Cubic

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
    (hq : size d (2*k) (nodes B d (2*k)) ≤ F.q)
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
  have hp := prepared_spec F hr E c hB hv u hf solve hU hinit hsolve hq hi hlen hc
  have hx := Cubic.finish_spec hs e T.y₀ U (prepared F (2*k) init solve) hp.2
  have hl : (prepared F (2*k) init solve).val.length = 2^(3*d-1) := by
    simp only [prepared,tabulate_val,List.length_map,(order_spec d).1,
      Project.branches_length,Columns.indices_length]
  refine ⟨hx.1.trans hp.1,?_⟩
  have hz := hx.2
  rw [hl,Columns.indices_length] at hz
  exact hz

end ECSolve.Integration
