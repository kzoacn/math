import ECSolve.PaperIntegration

/-! Geometric prefix rows plugged into the degree-bounded cached evaluator. -/
namespace ECSolve.Degree
open ECIdentity ECIdentity.Digits
open ECIdentity.Reassembly (Encoding)
open ECIdentity.Uniqueness (cut)
open ECSolve.TraceRead (Run)
open ECSolve.TraceRead.Dense (decode)
attribute [local instance] Pullback.colOrder

variable {K : Type*} [Field K] [DecidableEq K] {B d k N : ℕ} {w : Word B d}
    {v : Pullback.Forms B d} {hd : 0 < d} {h : Col d → ℕ} {T : Family.Data (Col d) K}

def geometricBoxes (run : Scalar.Solver) (E : Encoding K) (w : Word B d)
    (v : Pullback.Forms B d) (u : Word B d) (k N : ℕ) (ξ : K) (a : Signs d → K)
    (y : Col d → K) (U : Col d → Bool → List K)
    (init : Signs d → Expand.EdgeSlot d → Run (List K)) : K :=
  System.cached (Columns.indices d) k y U
    (fun ε => (Integration.row ξ (a ε) N (2*k) (init ε)
      (Expand.queryOracle run E v (2*k) u (w := w))).val)

theorem geometricBoxes_correct {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding K)
    (c : Edge.Label d → Kˣ) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (u : Word B d) {ξ : K} {a : Signs d → K}
    (hf : System.Recoverable T.y₀ T.Y k (Edge.prefixList (data T c) w v 0 u))
    {U : Col d → Bool → List K} {init : Signs d → Expand.EdgeSlot d → Run (List K)}
    (hU : ∀ i b, cut K (2*k) (decode (U i b) : PowerSeries K) = cut K (2*k) (T.Y i b))
    (hinit : ∀ ε i, decode (init ε i).val =
      Expand.orderedSlots (T.path ε) (T.seed ε) c (2*k) i)
    (hξ : ξ ≠ 0) (ha : ∀ ε, a ε ≠ 0) (sep : Geometric.Separated ξ N)
    (safe : ∀ ε, Integration.Safe ξ (a ε) N (init ε))
    (hn : (2*k+1)*Expand.edgeDegree B d (2*k) < N) (hk : 2*k < N) :
    geometricBoxes run E w v u k N ξ a T.y₀ U init =
      Edge.prefixList (values T.F c) w v 0 u := by
  rw [geometricBoxes, System.cached_eq (colLayout d)]
  refine Eq.trans (System.evaluate_correct (colLayout d) T.valid hf hU ?_)
    ((dest_maps T c).prefixList hB v 0 u)
  intro ε
  have he : (Edge.prefixList (data T c) w v 0 u).2 ε =
      Edge.prefixList (pathData T c ε) w v 0 u :=
    (branch_maps T c ε).prefixList hB v 0 u
  rw [he, Integration.row_eq hr E (T.path ε) (T.seed ε) c hB hv u (init ε) _
    (hinit ε) (fun b _ r => Expand.queryOracle_eq run E v (2*k) u b r)
    hξ (ha ε) sep (safe ε) hn hk,Flatten.cut_iff_trunc]
  exact PowerSeries.trunc_trunc_of_le _ le_rfl

end ECSolve.Degree
