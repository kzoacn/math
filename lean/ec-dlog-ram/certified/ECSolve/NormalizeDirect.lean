import ECSolve.NormalizeAll
import ECSolve.Pointwise

/-!
# A concrete reference program for the odd endpoint problem

This version uses the finite net evaluator one term at a time. It supplies
a fully specified implementation of the callback in Normalize.search.
Its linear scan within each prefix is intentionally visible in the code.
-/

namespace ECSolve.Normalize
open WeierstrassCurve WeierstrassCurve.Affine ECIdentity.Digits Finset

variable {K : Type*} [Field K] {W : Affine K} {b d m : ℕ}

def accumulate (w : ℕ → K) : ℕ → K
  | 0 => 0
  | n+1 => accumulate w n + w n

theorem accumulate_eq (w : ℕ → K) (n : ℕ) :
    accumulate w n = ∑ i ∈ range n, w i := by
  induction n with
  | zero => rw [accumulate,range_zero,sum_empty]
  | succ n ih => rw [accumulate,ih,sum_range_succ]

variable [DecidableEq K]

def directPrefixes (hsize : m < b^d) (C : Chart.Input K) : Driver.Prefixes K :=
  let wt := C.direct (digits b d m hsize)
  ⟨accumulate (wt 0),accumulate (wt Chart.Input.second)⟩

theorem direct_computes [Fintype K] (hb : Odd b) (hsize : m < b^d) (hm : Odd m) :
    Computes (K := K) (directPrefixes hsize) hsize := by
  intro C hd hp hq hP hQ _
  have he := number_digits hsize
  have hv (u : Fin 2 → ℤ) := C.direct_eq (Chart.Input.chosen_ok hq) hd hp
    (digits b d m hsize) hb (by rwa [he]) (by rwa [he]) (by rwa [he]) u
  constructor
  · intro n _
    simp only [directPrefixes,accumulate_eq,hv,Chart.Input.weights]
  · intro n _
    simp only [directPrefixes,accumulate_eq,hv,Chart.Input.weights]

def directSearch (P Q : W.Point) (hsize : m < b^d) :=
  search P Q d m (directPrefixes hsize)

theorem direct_correct [Fintype K] {P : W.Point} (hd : W.Δ ≠ 0)
    (hb : Odd b) (hsize : m < b^d) (hm : Odd m) (hc : (m:K) ≠ 0)
    (hP : m • P = 0) (Q : W.Point) :
    Solved P Q m (directSearch P Q hsize) :=
  search_correct hd hb hsize hm hc hP Q (direct_computes hb hsize hm)

/-- The radix and word length can be fixed by the given endpoint alone. -/
theorem ternary_size (m : ℕ) : m < 3^Nat.clog 3 (m+1) :=
  Nat.le_pow_clog (by decide) (m+1)

def odd (P Q : W.Point) (m : ℕ) := directSearch P Q (ternary_size m)

/-- This statement requires only smoothness and the supplied odd base
annihilator, with nonzero image in the field. Every target is allowed.
The bound counts calls to the prefix routine, including the initial read. -/
theorem odd_search [Fintype K] {P : W.Point} (hd : W.Δ ≠ 0) (hm : Odd m)
    (hc : (m:K) ≠ 0) (hP : m • P = 0) (Q : W.Point) :
    Solved P Q m (odd P Q m) :=
  direct_correct hd (by decide) (ternary_size m) hm hc hP Q

end ECSolve.Normalize
