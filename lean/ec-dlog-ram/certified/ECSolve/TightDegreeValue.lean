import ECSolve.TightDegreeControl
import ECSolve.DegreeValue

/-!
# Executable quartic-precision digit prefixes

The digit coordinates, ordered slots, Gaussian solver, field operations
and recovery equations are unchanged. The new precision determines the
lengths of all rows, the interpolation scan and the recovery system.
-/

namespace ECSolve.TightDegree

open Finset ECIdentity ECIdentity.Digits
open ECIdentity.Reassembly (Encoding)
open ECSolve.TraceRead.Dense (decode)

attribute [local instance] Pullback.colOrder

section Driver
variable {K A G : Type*} [Field K] [DecidableEq K] [AddCommGroup A] [AddCommGroup G]
    {B d : ℕ}

def driver (run : Scalar.Solver) (E : Encoding K) (pool : List K)
    (w : Word B d) (hd : 0 < d) (a r s : K) (D : Columns.Payload K d) (u : Word B d) : K :=
  let U := fun i b => (Family.rows (first hd) a r s D.x (Degree.seeds d pool)
    (precision B d) i b).val
  let z := Degree.seeds d pool
  let J := Family.input (first hd) a r s D.x z
  let start := fun ε => J.ordered (Family.signs (first hd) z ε) (first hd) (fun j => (D.c j).val)
    (precision B d)
  Degree.boxes run E w (D.v B hd) u (order B d) pool D.y U start

theorem driver_correct {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding K)
    {pool : List K} (hn : pool.Nodup) (hl : poolSize B d ≤ pool.length)
    {w : Word B d} {hd : 0 < d} {F : Frame A K} {π : A →+ G} {a : A}
    {D : Columns.Payload K d} {p : Columns.Plan F π a hd w}
    (hB : Odd B) (H : D.Realizes p) (hk : ∀ v, F.W v = 0 ↔ π v = 0)
    (u : Word B d) :
    driver run E pool w hd F.a F.r F.s D u = Edge.prefixList p.data w p.v 0 u := by
  let hz := Degree.seeds_ok hn ((sufficient_seeds B d).trans hl) (first hd)
  let T := Degree.family p hz
  have hx : D.x = T.x := funext H.x_eq
  have hy : D.y = T.y₀ := Degree.payload_y H hz
  have hf := recoverable H hz hk hB u
  dsimp only [driver]
  rw [H.v_eq, H.c_eq, hx, hy, ← Degree.family_data p hz]
  apply Degree.boxes_correct (T := T) hr E p.data.c hB p.represents hn u
    ((sufficient_scan B d).trans hl) hf
  · intro i b
    have he : @Family.rows (Col d) K _ inferInstance =
        @Family.rows (Col d) K _ (Pullback.colOrder d).toDecidableEq :=
      congrArg (fun eq => @Family.rows (Col d) K _ eq) (Subsingleton.elim _ _)
    rw [he]
    exact T.rows_correct (precision B d) i b
  · intro ε i
    change decode ((Family.input T.o T.F.a T.F.r T.F.s T.x T.z).ordered
      (Family.signs T.o T.z ε) T.o (fun j => (p.data.c j).val) (precision B d) i).val = _
    rw [Degree.branch_signs]
    exact (T.input_rep ε (precision B d)).ordered (T.seed ε) p.data.c i

end Driver

section Explicit
variable (F : Primary.Presentation) (C : Chart.Input F.K) (B : ℕ) {d m : ℕ}

def tightPrefixValue (hd : 0 < d) (hsize : m < B^d) (u : Fin 2 → ℤ) (N : ℕ) : F.K :=
  if hN : N < B^d then
    driver Gauss.solve (Scalar.encoding F) (F.pool (poolSize B d)) (digits B d m hsize)
      hd C.a C.r C.s (Columns.prepare C B hd u) (digits B d N hN)
  else 0

theorem tightPrefixValue_correct (hd : 0 < d) (hsize : m < B^d) (hΔ : C.curve.Δ ≠ 0)
    (hp : Long C.P) (hq : 9 ≤ Fintype.card F.K) (hpool : poolSize B d ≤ F.q)
    (hB : Odd B) (hm : Odd m) (hP : m • C.P = 0) (hQ : m • C.Q hΔ = 0)
    (hord : 12*d+6 < addOrderOf C.P) (u : Fin 2 → ℤ) (N : ℕ) (hN : N ≤ m+1) :
    tightPrefixValue F C B hd hsize u N = ∑ i ∈ range N, C.weights hq B d m hsize u i := by
  obtain ⟨p,H,h⟩ := Columns.prepared_prefix C hΔ hp hq hd hB hsize hm hP hQ hord u
  have hl := hN.trans_lt (Columns.next_lt hB hm hsize)
  rw [tightPrefixValue, dif_pos hl, ← h N hN, p.pre_eq hl]
  exact driver_correct Gauss.valid (Scalar.encoding F) (F.pool_distinct hpool)
    (F.pool_length _).ge hB H ((C.frame _).kernel (C.regular _ hΔ) (C.spans _) hp) _

/-- All prefixes used by either search coincide once both candidate pools fit. -/
theorem agrees (hd : 0 < d) (hsize : m < B^d) (hΔ : C.curve.Δ ≠ 0)
    (hp : Long C.P) (hq : 9 ≤ Fintype.card F.K) (hpool : Bounds.poolSize B d ≤ F.q)
    (hB : Odd B) (hm : Odd m) (hP : m • C.P = 0) (hQ : m • C.Q hΔ = 0)
    (hord : 12*d+6 < addOrderOf C.P) (u : Fin 2 → ℤ) (N : ℕ) (hN : N ≤ m+1) :
    tightPrefixValue F C B hd hsize u N = Degree.prefixValue F C B hd hsize u N := by
  have ht : 3 ≤ B := by
    obtain ⟨l,hl⟩ := hB
    by_contra! he
    have : B = 1 := by omega
    rw [this, one_pow] at hsize
    exact (Nat.not_lt_of_ge hm.pos) hsize
  rw [tightPrefixValue_correct F C B hd hsize hΔ hp hq ((poolSize_le ht d).trans hpool)
    hB hm hP hQ hord u N hN, Degree.prefixValue_correct F C B hd hsize hΔ hp hq hpool
    hB hm hP hQ hord u N hN]

end Explicit
end ECSolve.TightDegree
