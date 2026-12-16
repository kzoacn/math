import ECSolve.PaperDownstream

namespace ECSolve.Integration.Downstream
open TraceRead Project Degree.System
variable {ι K : Type*} [Field K] [DecidableEq ι] {s : List ι} {k : ℕ}

def destWork (n : ℕ) := 3+n*8+(24*(n+1)^2+12)
def outputWork (n k : ℕ) := 3+(k+1)*2^n*(destWork n+10)
def cellWork (n k : ℕ) := destWork n + 3+n*(1+1536*(2*k+1)^2+7)+3+
  1536*(2*k+1)^2+(4*(2*k)+3)+4

theorem dest_bound (hs : Layout s) (y : ι → K) (a : Term ι k) :
    (destination s (fun i => ⟨y i,1⟩) a).cost ≤ destWork s.length := by
  have h := scalarProd_cost (v := fun i => (⟨y i,1⟩ : Run K)) (m := 1)
    (fun _ => le_rfl) (select s a.2)
  have hl := select_length s a.2
  have hc := selectionCost_le hs a.2
  unfold destination destWork
  split <;> dsimp only <;> omega

theorem output_bound (hs : Layout s) (y : ι → K) (x : Col ι k → K) :
    (Project.read s y x).cost ≤ outputWork s.length k := by
  unfold Project.read readWith outputWork
  rw [← terms_length]
  generalize terms s k = as
  induction as with
  | nil => simp [accumulate]
  | cons a as ih =>
    have h := dest_bound hs y a
    simp only [accumulate,List.length_cons,Nat.succ_mul]
    omega

theorem extract_bound (hs : Layout s) (v : ι → Run (List K)) (g : Run (List K))
    (hv : ∀ i, (v i).cost ≤ 1) (hg : g.cost ≤ 3)
    (n : Fin (2*k+1)) (a : Term ι k) :
    (extract s v g n a).cost ≤ cellWork s.length k := by
  have hc := selectionCost_le hs a.2
  have hp := (seriesProd_cost (2*k) hv (select s a.2)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (select_length s a.2)) _)
  let p := seriesProd (2*k) v (select s a.2)
  have hm := Jet.mul_cost (2*k) p.val g.val
  have hr := Dense.cost_read (Jet.mul (2*k) p.val g.val).val (n.val-a.1.val)
  unfold p at hm hr
  unfold extract cellWork destWork
  split <;> dsimp only <;> omega

theorem cell_bound (hs : Layout s) (y : ι → K) (U : ι → Bool → List K)
    (u : (ι → Bool) → List K) (i : Row ι k) (j : Col ι k) :
    (Project.entry s y U u i j).cost ≤ cellWork s.length k := by
  obtain ⟨b,a⟩ := j
  rcases i with _|⟨ε,n⟩
  · have h := dest_bound hs y a
    cases b <;> simp only [Project.entry,entryWith,Bool.false_eq_true,↓reduceIte,cellWork] <;> omega
  · unfold Project.entry
    rw [entryWith]
    apply extract_bound hs _ _ (fun _ => le_rfl)
    cases b <;> simp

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

theorem finished_bound {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding F.K)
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
    (finish (Columns.indices d) k T.y₀ U (prepared F (2*k) init solve)).val =
      Edge.prefixList (values T.F c) w v 0 u ∧
    (finish (Columns.indices d) k T.y₀ U (prepared F (2*k) init solve)).cost ≤
      finishWork (3*d-1) k (totalWork F.degree B d (2*k) A C) (2^(3*d-1))
        (cellWork (3*d-1) k) (outputWork (3*d-1) k) := by
  have hs : Project.Layout (Columns.indices d) := ⟨Columns.indices_nodup d,Columns.mem_indices⟩
  have h := finished_spec F hr E c hB hv u hf solve hU hinit hsolve hq hi hlen hc
    (cell_bound hs T.y₀ U (Degree.System.fetch (prepared F (2*k) init solve).val))
    (output_bound hs T.y₀)
  rw [Columns.indices_length] at h
  exact h

end ECSolve.Integration
