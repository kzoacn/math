import ECSolve.DegreeFamily
import ECSolve.DegreeCache
import ECSolve.ColumnsTable
import ECSolve.ExpandCall

/-!
# From scalar boxes to a field element at the destination

Interpolation runs once on each branch at twice the common degree.
Its output rows are saved before the simultaneous numerator and
denominator reconstruction. Neither the true denominator nor the
projecting weights are inputs of this computation.
-/

namespace ECSolve.Degree

open ECIdentity ECIdentity.Digits
open ECIdentity.Reassembly (Encoding)
open ECIdentity.Uniqueness (cut)
open ECSolve.TraceRead (Run)
open ECSolve.TraceRead.Dense (decode)

attribute [local instance] Pullback.colOrder

variable {K : Type*} [Field K] {B d k L : ℕ} {w : Word B d} {v : Pullback.Forms B d}
    {hd : 0 < d} {h : Col d → ℕ} {T : Family.Data (Col d) K} {D : Product d K}

theorem colLayout (d : ℕ) : Project.Layout (Columns.indices d) :=
  ⟨Columns.indices_nodup d, Columns.mem_indices⟩

theorem Control.recoverable (ctl : Control T B L D) (hD : D.1 ≠ 0) (c : Edge.Label d → Kˣ)
    (hB : Odd B) (hv : Edge.RepresentsAll hd h w v) (u : Word B d) :
    System.Recoverable T.y₀ T.Y (order B d L) (Edge.prefixList (data T c) w v 0 u) := by
  refine ⟨D^exponent B d, ?_, (ctl.denominator.mono (Nat.le_succ L)).pow _,
    ctl.poly c hB hv u⟩
  change dest (D^exponent B d) ≠ 0
  rw [map_pow]
  exact pow_ne_zero _ hD

variable [DecidableEq K]

/-- The only expensive callback per sign is the interpolation program. -/
def prefixRow (run : Scalar.Solver) (E : Encoding K) (w : Word B d)
    (v : Pullback.Forms B d) (u : Word B d) (m : ℕ) (pool : List K)
    (init : Expand.EdgeSlot d → Run (List K)) : List K :=
  (Expand.prefixProgram w m pool init (Expand.queryOracle run E v m u)).val

def boxes (run : Scalar.Solver) (E : Encoding K) (w : Word B d)
    (v : Pullback.Forms B d) (u : Word B d) (k : ℕ) (pool : List K)
    (y : Col d → K) (U : Col d → Bool → List K)
    (init : Signs d → Expand.EdgeSlot d → Run (List K)) : K :=
  System.cached (Columns.indices d) k y U
    (fun ε => prefixRow run E w v u (2*k) pool (init ε))

variable {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding K)
    (c : Edge.Label d → Kˣ) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    {pool : List K} (hn : pool.Nodup) {m : ℕ} (hc : Expand.edgeScan B d m ≤ pool.length)

include hr hB hv hn hc in
theorem row_cut (u : Word B d) (ε : Signs d) {init : Expand.EdgeSlot d → Run (List K)}
    (hinit : ∀ i, decode (init i).val = Expand.orderedSlots (T.path ε) (T.seed ε) c m i) :
    cut K m (decode (prefixRow run E w v u m pool init) : PowerSeries K) =
      cut K m ((Edge.prefixList (data T c) w v 0 u).2 ε) := by
  have he : (Edge.prefixList (data T c) w v 0 u).2 ε =
      Edge.prefixList (pathData T c ε) w v 0 u :=
    (branch_maps T c ε).prefixList hB v 0 u
  rw [he, prefixRow, Expand.prefixProgram_eq hr E (T.path ε) (T.seed ε) c hB hv u hn hc
    init _ hinit (fun b _ r => Expand.queryOracle_eq run E v m u b r),
    Flatten.cut_iff_trunc]
  exact PowerSeries.trunc_trunc_of_le _ le_rfl

include hr hB hv hn in
theorem boxes_correct (u : Word B d) (hscan : Expand.edgeScan B d (2*k) ≤ pool.length)
    (hf : System.Recoverable T.y₀ T.Y k (Edge.prefixList (data T c) w v 0 u))
    {U : Col d → Bool → List K} {init : Signs d → Expand.EdgeSlot d → Run (List K)}
    (hU : ∀ i b, cut K (2*k) (decode (U i b) : PowerSeries K) = cut K (2*k) (T.Y i b))
    (hinit : ∀ ε i, decode (init ε i).val =
      Expand.orderedSlots (T.path ε) (T.seed ε) c (2*k) i) :
    boxes run E w v u k pool T.y₀ U init = Edge.prefixList (values T.F c) w v 0 u := by
  rw [boxes, System.cached_eq (colLayout d)]
  refine Eq.trans (System.evaluate_correct (colLayout d) T.valid hf hU ?_)
    ((dest_maps T c).prefixList hB v 0 u)
  intro ε
  exact row_cut hr E c hB hv hn hscan u ε (hinit ε)

end ECSolve.Degree
