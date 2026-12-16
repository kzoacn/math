import ECSolve.DegreePrefix
import ECSolve.JetSlots

/-!
# Exact prefix evaluation on the explicit field

The computation takes an ordinary normalized curve input, a digit plan
size and a prefix endpoint. The qualifying geometric conditions are
proof hypotheses and are absent from the evaluator.
-/

namespace ECSolve.Degree

open Finset ECIdentity

theorem ordered_accurate {K : Type*} [Field K] {d : ℕ} :
    Accurate (K := K) (d := d) Jet.Input.ordered :=
  fun h hs c i => h.ordered hs c i

variable (F : Primary.Presentation) (C : Chart.Input F.K) (B : ℕ) {d m : ℕ}

def prefixValue (hd : 0 < d) (hsize : m < B^d) (u : Fin 2 → ℤ) (N : ℕ) : F.K :=
  prefixWith F C B Jet.Input.ordered hd hsize u N

theorem prefixValue_correct (hd : 0 < d) (hsize : m < B^d) (hΔ : C.curve.Δ ≠ 0)
    (hp : Long C.P) (hq : 9 ≤ Fintype.card F.K) (hpool : Bounds.poolSize B d ≤ F.q)
    (hB : Odd B) (hm : Odd m) (hP : m • C.P = 0) (hQ : m • C.Q hΔ = 0)
    (hord : 12*d+6 < addOrderOf C.P) (u : Fin 2 → ℤ) (N : ℕ) (hN : N ≤ m+1) :
    prefixValue F C B hd hsize u N = ∑ i ∈ range N, C.weights hq B d m hsize u i :=
  prefixWith_correct F C B ordered_accurate hd hsize hΔ hp hq hpool hB hm hP hQ hord u N hN

end ECSolve.Degree
