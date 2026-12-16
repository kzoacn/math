import ECSolve.PaperFineReader
import ECSolve.PaperFineProjection
import ECSolve.PaperCubicFinish

namespace ECSolve.FineDigits
open ECIdentity Digits Uniqueness PaperRate TraceRead
open TraceRead.Dense (decode)
attribute [local instance] Pullback.colOrder

variable {K : Type} [Field K] [DecidableEq K] {a Y d B : ℕ}

structure Table (K : Type) (a : ℕ) where
  rows : List (Degree.Signs a × List K)
  batch : Batch

abbrev Builder := (F : Primary.Presentation) → (Y d B a : ℕ) → 0 < a →
  Word Y d → Word B a → Pullback.Forms B a → (Edge.Label a → F.Kˣ) →
  F.K → F.K → F.K → (Col a → F.K) → (Col a → F.K) → Table F.K a

abbrev Addresses := (a k : ℕ) → Cubic.Address (Option (Degree.System.Col (Col a) k))

def Accurate (make : Builder) (F : Primary.Presentation) (Y d B a : ℕ) (ha : 0 < a) : Prop :=
  ∀ (T : Family.Data (Col a) F.K), T.o = first ha → T.Positions → T.F.curve.Δ ≠ 0 →
    ∀ (w : Word Y d) (z : Word B a) (h : Col a → ℕ) (v : Pullback.Forms B a),
      Odd Y → (∀ m u, Admissible w m u → Represents ha h m u (v m u)) →
      ∀ c : Edge.Label a → F.Kˣ, ∀ ε,
      let table := make F Y d B a ha w z v c T.F.a T.F.r T.F.s T.x T.z
      let k := order Y d B a
      cut F.K (2*k) (decode (Degree.System.fetch table.rows ε) : PowerSeries F.K) =
        cut F.K (2*k) (ringBoxes (Degree.pathData T c ε) w v z)

def seedCount (a : ℕ) := 2*(3*a-1)+4

def engine (make : Builder) (addr : Addresses) : Engine :=
  fun F Y d B a ha w x r s D z =>
    let k := order Y d B a
    let seeds := Degree.seeds a (F.pool (seedCount a))
    let table := make F Y d B a ha w z (forms B ha D.h) D.c x r s D.x seeds
    let cols := Columns.indices a
    let ys := Expand.Dense.tabulate
      (fun p : Col a × Bool =>
        let y := Family.rows (first ha) x r s D.x seeds (2*k) p.1 p.2
        ⟨(p,y.val),y.cost+2⟩)
      (Degree.System.pairs cols)
    let result := Cubic.finish cols (addr a k) D.y
      (fun i b => Degree.System.fetch ys.val (i,b)) ⟨table.rows, table.batch.setup⟩
    (result.val,⟨result.cost + ys.cost,table.batch.nodes⟩)

theorem engine_valid (make : Builder) (addr : Addresses) (F : Primary.Presentation)
    (ha : 0 < a) (hb : 0 < B) (hpool : seedCount a ≤ F.q)
    (ok : Accurate make F Y d B a ha) :
    ValidAt (engine make addr) F Y d B a ha := by
  intro C hΔ hp hq m hsize u p D H hY hy cap w z
  let hz := Degree.seeds_ok (F.pool_distinct hpool)
    ((F.pool_length (seedCount a)).ge) (first ha)
  let T := Degree.family p hz
  have ht := Degree.positions p hz ((C.frame _).kernel (C.regular _ hΔ) (C.spans _) hp)
  have hv : ∀ m t, Admissible w m t → Represents ha p.h m t (forms B ha p.h m t) :=
    fun _ _ => represents ha hb hy cap p.first_zero p.bound
  have hx : D.x = T.x := funext H.x_eq
  have hy' : D.y = T.y₀ := Degree.payload_y H hz
  have hf := recoverable ht hY hv p.data.c z
  dsimp only [engine]
  rw [H.h_eq,H.c_eq,hx,hy']
  rw [(Cubic.finish_spec (Degree.colLayout a) _ _ _ _ le_rfl).1]
  refine (Degree.System.evaluate_correct (Degree.colLayout a) T.valid hf ?_ ?_).trans
    (destination T p.data.c w hY _ z)
  · intro i b
    rw [Expand.Dense.tabulate_val]
    have he := Degree.System.fetch_tabulate (fun p : Col a × Bool =>
      (Family.rows (first ha) C.a C.r C.s T.x (Degree.seeds a (F.pool (seedCount a)))
        (2*order Y d B a) p.1 p.2).val) (Degree.System.pair_mem (Degree.colLayout a) i b)
    unfold Degree.System.tabulate at he
    rw [he]
    exact T.rows_correct _ i b
  · intro ε
    rw [branch T p.data.c w hY]
    exact ok T rfl ht hΔ w z p.h _ hY hv p.data.c ε

end ECSolve.FineDigits

namespace ECSolve.FineDigits
open PaperRate PaperRate.LiftedSearch Primary Normalize TraceCRT.BinaryPT

/-- The guard used by the adaptive search covers the fine seed list,
so the only remaining correctness premise concerns the table builder.
The exceptional branch calls the finite scan and emits no batches. -/
theorem run_builder (make : Builder) (addr : Addresses) (D : CurveInput)
    (ok : room D → Accurate make (oddInput D).presentation (input D).B
      (input D).d (radix D) (width D) (width_pos D)) :
    let z := LiftedSearch.run D (reader (engine make addr) D)
    Specification.correctPair D z.1.1 z.1.2 ∧
    z.2.length ≤ overhead 4 (bitSpan D.q) ∧
    ∀ b ∈ z.2, ∃ C q, Driver.Within (oddModulus D) q ∧
      b = (reader (engine make addr) D C q).2 := by
  apply run_correct
  intro hr
  have hb : 0 < radix D := (Nat.succ_pos _).trans_le (Admissible.base_bounds _ _).1
  exact engine_valid make addr _ _ hb (seed_room D hr) (ok hr)

end ECSolve.FineDigits
