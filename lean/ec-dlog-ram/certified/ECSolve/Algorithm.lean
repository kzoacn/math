import ECSolve.SmallField
import ECSolve.DegreeValue
import ECSolve.NormalizeDecode

/-!
# The complete algorithm on explicit finite-field inputs

No oracle or uncomputed auxiliary parameter is supplied. On a sufficiently
large field the actual prefix evaluator uses the lifted coordinates, box
sums computed by the rational phase algorithm, and a simultaneous linear
solve. If the field is too small for the scan it instead uses a direct
search. The bit program for this split is established separately.
-/

namespace ECSolve.Algorithm
open Primary TraceCRT.BinaryPT Bounds

theorem computes (F : Presentation) {B d m : ℕ} (hd : 0 < d) (hsize : m < B^d)
    (hpool : poolSize B d ≤ F.q) (hb : Odd B) (hm : Odd m) :
    Normalize.Computes (Normalize.decode Degree.prefixValue F B hd hsize) hsize := by
  intro C hΔ hp hq hP hQ hord
  have H := Degree.prefixValue_correct F C B hd hsize hΔ hp hq hpool hb hm hP hQ hord
  exact ⟨H 0,fun n hn => H Chart.Input.second n (hn.trans (Nat.le_succ _))⟩

def fastPart (D : CurveInput) (m : ℕ)
    (hsize : m < oddRadix D.q ^ columns D.q) : Answer :=
  (Normalize.search D.P D.Q (columns D.q) m
    (Normalize.decode Degree.prefixValue D.presentation (oddRadix D.q)
      (columns_pos D.q) hsize)).pair

/-- The bound check is redundant on every projected input. -/
def odd (D : CurveInput) (m : ℕ) : Answer :=
  if tableSize D.q ≤ D.q then
    if h : m < oddRadix D.q ^ columns D.q then fastPart D m h else (0,none)
  else finiteScan D m

theorem room {D : CurveInput} {m : ℕ} (hr : Ready D m) :
    m < oddRadix D.q ^ columns D.q :=
  lt_trans (Nat.lt_succ_self m) (oddRadix_capacity hr.size)

theorem fastPart_eq {D : CurveInput} {m : ℕ} (hr : Ready D m) (ht : tableSize D.q ≤ D.q) :
    fastPart D m (room hr) = Normalize.inputOdd D m :=
  Normalize.inputOdd_of_search D (oddRadix_odd _) (room hr) hr.odd hr.cast hr.base
    (computes _ (columns_pos _) (room hr) ht (oddRadix_odd _) hr.odd)

theorem odd_eq {D : CurveInput} {m : ℕ} (hr : Ready D m) : odd D m = Normalize.inputOdd D m := by
  rw [odd]
  split
  next h => rw [dif_pos (room hr)];exact fastPart_eq hr h
  exact finiteScan_eq hr

/-- Computes the exact order and the least logarithm or no solution. -/
def run : CurveInput → Answer := decode Count.annihilator odd

def result (D : CurveInput) : Option ℕ := (run D).2

theorem run_eq (D : CurveInput) : run D = reference D := by
  change complete D (Count.annihilator D) (odd (projected D).1 (projected D).2) = _
  rw [odd_eq (projected_ready D)]
  rfl

theorem period (D : CurveInput) : (run D).1 = addOrderOf D.P := by
  rw [run_eq, reference_period]

/-- Correctness of the concrete algorithm. Its input has no order,
factorization, auxiliary points or membership promise. -/
theorem correct (D : CurveInput) :
    (result D = none ↔ ¬ ∃ n : ℕ, n • D.P = D.Q) ∧
    ∀ n : ℕ, result D = some n ↔
      n • D.P = D.Q ∧ ∀ k : ℕ, k • D.P = D.Q → n ≤ k := by
  unfold result
  rw [run_eq]
  exact Primary.result_correct D

end ECSolve.Algorithm
