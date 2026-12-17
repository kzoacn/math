import ECSolve.PaperIntegrationMoreSetup

/-! Matrix materialization uses nested counted traversals. Elimination uses
a block RAM model with a cubic tariff per cached row (quadratic coordinate
work with linear list lookup), and the same tariff for normalization.
The tariff is a definition of this model, not a simulation theorem. -/
namespace ECSolve.Integration.Downstream
open Expand Expand.Dense TraceRead QuotientLinear QuotientLinear.Eliminate

variable {I J K : Type*} [Field K]

def materialize (M : J → I → Run K) (cs : List I) (rs : List J) :
    Run (List (Column I K)) :=
  tabulate (fun j =>
    let t := tabulate (fun i =>
      let a := M j i
      ⟨(i,a.val),a.cost+3⟩) cs
    ⟨⟨t.val⟩,t.cost+3⟩) rs

def matrixWork (r n A : ℕ) := 2+r*(2+n*(A+3+6)+3+6)

omit [Field K] in
theorem materialize_spec (M : J → I → Run K) (cs : List I) (rs : List J)
    {A : ℕ} (h : ∀ j i, (M j i).cost ≤ A) :
    (materialize M cs rs).val = Cached.store (Matrix.of fun j i => (M j i).val) cs rs ∧
    (materialize M cs rs).cost ≤ matrixWork rs.length cs.length A := by
  constructor
  · simp only [materialize,tabulate_val,Cached.store,save,Matrix.of_apply]
  · unfold materialize matrixWork
    apply tabulate_cost
    intro j _
    apply Nat.add_le_add_right
    apply tabulate_cost
    exact fun i _ => Nat.add_le_add_right (h j i) _

variable [DecidableEq K] [Fintype I] [DecidableEq I]

def tariff (n : ℕ) := 100*(n+1)^3

def sweep (cs : List I) : List (Column I K) → Run (List (Column I K))
  | [] => ⟨standard K cs,tariff cs.length⟩
  | r :: rs =>
    let t := sweep cs rs
    ⟨Cached.step cs r.read t.val,t.cost+tariff t.val.length⟩

theorem sweep_spec (cs : List I) (rs : List (Column I K)) :
    (sweep cs rs).val = Cached.run cs rs ∧
    (sweep cs rs).val.length = cs.length ∧
    (sweep cs rs).cost = (rs.length+1)*tariff cs.length := by
  induction rs with
  | nil => simp [sweep,Cached.run,standard]
  | cons r rs ih =>
    rw [sweep,Cached.run]
    refine ⟨by simp only [ih.1],?_,?_⟩
    · simp only [Cached.step,Cached.scores,List.length_map,ih.2.1]
    · simp only [ih.2.1,ih.2.2,List.length_cons,Nat.succ_mul]

def linear (M : J → I → Run K) (b : J → K) (rs : List J) (cs : List I) :
    Run (Column I K) :=
  let cols := none :: cs.map some
  let m := materialize (fun j i => i.elim (⟨-b j,3⟩ : Run K) (M j)) cols rs
  let t := sweep cols m.val
  ⟨Cached.particular cs t.val,m.cost+t.cost+tariff cols.length⟩

def linearWork (r n A : ℕ) :=
  matrixWork r (n+1) (max 3 A) + (r+1)*tariff (n+1) + tariff (n+1)

theorem linear_spec (M : J → I → Run K) (b : J → K) (rs : List J) (cs : List I)
    {A : ℕ} (h : ∀ j i, (M j i).cost ≤ A) :
    (linear M b rs cs).val = result (fun j i => (M j i).val) b rs cs ∧
    (linear M b rs cs).cost ≤ linearWork rs.length cs.length A := by
  let L := fun j (i : Option I) => i.elim (⟨-b j,3⟩ : Run K) (M j)
  let cols := none :: cs.map some
  have hm := materialize_spec L cols rs (A := max 3 A) (by
    rintro j (_ | i)
    · exact le_max_left _ _
    · exact (h j i).trans (le_max_right _ _))
  have he : (Matrix.of fun j i => (L j i).val) =
      augment (Matrix.of fun j i => (M j i).val) b := by
    ext j i
    cases i <;> rfl
  have hs := sweep_spec cols (materialize L cols rs).val
  have hc : cols.length = cs.length+1 := by simp [cols]
  unfold linear
  dsimp only
  constructor
  · rw [hs.1,hm.1,he]
    rfl
  · have hl : (materialize L cols rs).val.length = rs.length := by
      rw [hm.1,Cached.store,List.length_map]
    rw [hs.2.2,hl]
    have hh := Nat.add_le_add_right (Nat.add_le_add_right hm.2
      ((rs.length+1)*tariff cols.length)) (tariff cols.length)
    rw [hc] at hh
    simpa only [L,cols,List.length_cons,List.length_map,linearWork] using hh

end ECSolve.Integration.Downstream

namespace ECSolve.Integration.Downstream
open TraceRead Degree.System
variable {ι K : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

/-- The per-cell surcharge covers a full table scan with sign comparisons.
The last pass charges an additional traversal of the saved column per term. -/
def finish (s : List ι) (k : ℕ) (y : ι → K) (U : ι → Bool → List K)
    (t : Run (List ((ι → Bool) × List K))) : Run K :=
  let rs := rowList s k
  let cs := colList s k
  let x := linear (Project.entry s y U (fetch t.val)) rhs rs cs
  let z := Project.read s y x.val.read
  ⟨z.val,t.cost+x.cost+z.cost+
    (rs.length+1)*(cs.length+1)*(t.val.length+1)*20*(s.length+1)^2+
    20*(cs.length+1)^2*(s.length+1)^2⟩

def finishWork (d k P L A C : ℕ) :=
  let r := 1 + 2^d*(2*k+1)
  let n := 2*((k+1)*2^d)
  P+linearWork r n A+C+(r+1)*(n+1)*(L+1)*20*(d+1)^2+20*(n+1)^2*(d+1)^2

theorem finish_spec (s : List ι) (k : ℕ) (y : ι → K) (U : ι → Bool → List K)
    (t : Run (List ((ι → Bool) × List K))) {P A C : ℕ}
    (hp : t.cost ≤ P)
    (ha : ∀ i : Row ι k, ∀ j : Col ι k, (Project.entry s y U (fetch t.val) i j).cost ≤ A)
    (hc : ∀ x : Col ι k → K, (Project.read s y x).cost ≤ C) :
    (finish s k y U t).val = evaluate s k y U (fetch t.val) ∧
    (finish s k y U t).cost ≤ finishWork s.length k P t.val.length A C := by
  have hx := linear_spec (Project.entry s y U (fetch t.val)) rhs (rowList s k) (colList s k) ha
  unfold finish
  dsimp only
  constructor
  · rw [hx.1]
    rfl
  · unfold finishWork
    rw [← rowList_length s k,← colList_length s k]
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add hp hx.2) (hc _)) _) _

end ECSolve.Integration.Downstream

namespace ECSolve.Integration
open Expand Expand.Dense TraceRead ECIdentity ECIdentity.Digits Degree
open TraceRead.Dense (decode)
open ECIdentity.Reassembly (Encoding)
open ECIdentity.Uniqueness (cut)
attribute [local instance] Pullback.colOrder

variable (F : Primary.Presentation) {B d k : ℕ} {w : Word B d}
    {v : Pullback.Forms B d} {hd : 0 < d} {h : Col d → ℕ} {T : Family.Data (Col d) F.K}

open Downstream

theorem finished_spec {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding F.K)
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
    {M R : ℕ}
    (hm : ∀ i : Degree.System.Row (Col d) k, ∀ j : Degree.System.Col (Col d) k,
      (Project.entry (Columns.indices d) T.y₀ U
        (Degree.System.fetch (prepared F (2*k) init solve).val) i j).cost ≤ M)
    (hrd : ∀ x : Degree.System.Col (Col d) k → F.K,
      (Project.read (Columns.indices d) T.y₀ x).cost ≤ R) :
    (finish (Columns.indices d) k T.y₀ U (prepared F (2*k) init solve)).val =
      Edge.prefixList (values T.F c) w v 0 u ∧
    (finish (Columns.indices d) k T.y₀ U (prepared F (2*k) init solve)).cost ≤
      finishWork (3*d-1) k (totalWork F.degree B d (2*k) A C) (2^(3*d-1)) M R := by
  have hp := prepared_spec F hr E c hB hv u hf solve hU hinit hsolve hq hi hlen hc
  have hx := finish_spec (Columns.indices d) k T.y₀ U (prepared F (2*k) init solve)
    hp.2 hm hrd
  have hl : (prepared F (2*k) init solve).val.length = 2^(3*d-1) := by
    simp only [prepared,tabulate_val,List.length_map,(order_spec d).1,
      Project.branches_length,Columns.indices_length]
  refine ⟨hx.1.trans hp.1,?_⟩
  have hz := hx.2
  rw [hl,Columns.indices_length] at hz
  exact hz

end ECSolve.Integration
