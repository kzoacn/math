import ECSolve.DegreeDriver
import ECSolve.Pool
import ECSolve.ScalarExact

/-!
# Digit prefix calculation over an explicit finite field

The field presentation supplies both the multiplicative encoding for
the exact scalar solver and the short list of distinct candidate nodes.
The auxiliary chart in the correctness statement is absent from the
calculation.
-/

namespace ECSolve.Degree

open Finset ECIdentity ECIdentity.Digits

variable (F : Primary.Presentation) (C : Chart.Input F.K) (B : ℕ) {d m : ℕ}

/-- The zero outside the representable range makes the function total.
The two searches never need that branch. -/
def prefixWith (init : Initializer F.K d) (hd : 0 < d) (hsize : m < B^d)
    (u : Fin 2 → ℤ) (N : ℕ) : F.K :=
  if hN : N < B^d then
    driver init Gauss.solve (Scalar.encoding F) (F.pool (Bounds.poolSize B d))
      (digits B d m hsize) hd C.a C.r C.s (Columns.prepare C B hd u) (digits B d N hN)
  else 0

theorem prefixWith_correct {init : Initializer F.K d} (hi : Accurate init)
    (hd : 0 < d) (hsize : m < B^d) (hΔ : C.curve.Δ ≠ 0) (hp : Long C.P)
    (hq : 9 ≤ Fintype.card F.K) (hpool : Bounds.poolSize B d ≤ F.q)
    (hB : Odd B) (hm : Odd m) (hP : m • C.P = 0) (hQ : m • C.Q hΔ = 0)
    (hord : 12*d+6 < addOrderOf C.P) (u : Fin 2 → ℤ) (N : ℕ) (hN : N ≤ m+1) :
    prefixWith F C B init hd hsize u N = ∑ i ∈ range N, C.weights hq B d m hsize u i := by
  obtain ⟨p,H,h⟩ := Columns.prepared_prefix C hΔ hp hq hd hB hsize hm hP hQ hord u
  have hl := hN.trans_lt (Columns.next_lt hB hm hsize)
  rw [prefixWith, dif_pos hl, ← h N hN, p.pre_eq hl]
  exact driver_correct hi Gauss.valid (Scalar.encoding F) (F.pool_distinct hpool)
    (F.pool_length _).ge hB H ((C.frame _).kernel (C.regular _ hΔ) (C.spans _) hp) _

end ECSolve.Degree
