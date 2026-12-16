import ECSolve.ExpandOrdered

/-!
# Charged prefix readout

The initial rows and the scalar sums are called as subroutines.  The
work bound accounts for one initial row per slot and one scalar query
per request at each selected node.  Additional work consists of dense
evaluation, selection, accumulation and interpolation.
-/

namespace ECSolve.Expand

open Polynomial ECIdentity ECIdentity.Digits
open ECSolve.TraceRead (Run)
open ECIdentity.Reassembly (Encoding)
open ECSolve.TraceRead.Dense (decode)

attribute [local instance] Pullback.colOrder

variable {L : Type*} [Field L] [DecidableEq L]
    {B d K : ℕ} {w : Word B d} {v : Pullback.Forms B d}
    {hd : 0 < d} {h : Col d → ℕ}

def prefixProgram (w : Word B d) (K : ℕ) (pool : List L)
    (init : EdgeSlot d → Run (List L)) (solve : List L → Request w → Run L) : Run (List L) :=
  Dense.run K (edgeDegree B d K) pool (slots d) init (queryOrder w) solve

def prefixWork (B d K A C : ℕ) :=
  Dense.work K (edgeDegree B d K) (edgeScan B d K) (edgeSlots d) (2*d^2*4^d) A C

theorem prefixProgram_len (K : ℕ) (pool : List L) (init : EdgeSlot d → Run (List L))
    (solve : List L → Request w → Run L) :
    (prefixProgram w K pool init solve).val.length ≤ K+1 :=
  Dense.run_len _ _ _ _ _ _ _

theorem prefixProgram_cost {pool : List L} (hp : pool.length = edgeScan B d K)
    (init : EdgeSlot d → Run (List L)) (solve : List L → Request w → Run L)
    {A C : ℕ} (ha : ∀ i, (init i).cost ≤ A) (hl : ∀ i, (init i).val.length ≤ K+2)
    (hc : ∀ b : EdgeSlot d → L, (∀ i, b i ≠ 0) →
      ∀ req, (solve ((slots d).list.map b) req).cost ≤ C) :
    (prefixProgram w K pool init solve).cost ≤ prefixWork B d K A C := by
  have h := Dense.run_cost (K := K) (D := edgeDegree B d K) (pool := pool)
    (slots d) init (queryOrder w) solve ha hl (fun _ hx => hc _ (samples_nonzero B K _ _ hx))
  rw [hp, edge_slot_count] at h
  refine h.trans ?_
  dsimp only [prefixWork, Dense.work]
  gcongr
  exact requests w

theorem prefixProgram_eq {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding L)
    {z : Col d → L} {o : Col d} (P : Chart.Path z o) (hs : Chart.Seeds z o)
    (c : Edge.Label d → Lˣ) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (u : Word B d) {pool : List L} (hn : pool.Nodup) (hc : edgeScan B d K ≤ pool.length)
    (init : EdgeSlot d → Run (List L)) (solve : List L → Request w → Run L)
    (hinit : ∀ i, decode (init i).val = orderedSlots P hs c K i)
    (hsolve : ∀ b : EdgeSlot d → L, (∀ i, b i ≠ 0) → ∀ req,
      (solve ((slots d).list.map b) req).val = explicitReply run E v K u b req) :
    decode (prefixProgram w K pool init solve).val =
      PowerSeries.trunc (K+1) (Edge.prefixList (pathValues P hs (liftUnits c)) w v 0 u) := by
  let U := Dense.input init
  have hu : U = orderedSlots P hs c K := funext hinit
  let r := fun (req : Request w) x => (solve ((slots d).list.map (scalar U x)) req).val
  have ht : ∀ req x, x ∈ samples B K pool U →
      r req x = explicitReply run E v K u (scalar U x) req :=
    fun req _ hx => hsolve _ (samples_nonzero _ _ _ _ hx) req
  rw [prefixProgram, Dense.run_val (slots d) init (queryOrder w) solve hn]
  exact (Flatten.cut_iff_trunc _ _ _).mp (ordered_recovery P hs c hv hr E hB u hn hc hu ht)

end ECSolve.Expand
