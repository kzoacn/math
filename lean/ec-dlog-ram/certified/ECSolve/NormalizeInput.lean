import ECSolve.NormalizeDirect
import ECSolve.PrimaryInput

/-!
# The odd problem on encoded finite fields

The reference output keeps only the order and option. This pair is
invariant under changes of radix and correct prefix algorithms.
-/

namespace ECSolve.Normalize
open ECSolve.Primary ECIdentity.Search

def Result.pair (z : Result) : ℕ × Option ℕ := (z.period,z.answer)

theorem Solved.unique {G : Type*} [AddGroup G] {P Q : G} {m n : ℕ} {r s : Result}
    (hr : Solved P Q m r) (hs : Solved P Q n s) : r.pair = s.pair :=
  Prod.ext (hr.period.trans hs.period.symm) (hr.valid.unique hs.valid)

def inputOdd (D : CurveInput) (m : ℕ) : ℕ × Option ℕ := (odd D.P D.Q m).pair

theorem inputOdd_correct (D : CurveInput) {m : ℕ} (hm : Odd m) (hc : (m : D.K) ≠ 0)
    (hP : m • D.P = 0) :
    (inputOdd D m).1 = addOrderOf D.P ∧ Valid D.P D.Q (inputOdd D m).2 := by
  have h := odd_search D.smooth hm hc hP D.Q
  exact ⟨h.period,h.valid⟩

theorem inputOdd_of_search (D : CurveInput) {b d m : ℕ} (hb : Odd b) (hsize : m < b^d)
    (hm : Odd m) (hc : (m : D.K) ≠ 0) (hP : m • D.P = 0)
    {make : Chart.Input D.K → Driver.Prefixes D.K} (h : Computes make hsize) :
    (search D.P D.Q d m make).pair = inputOdd D m :=
  (search_correct D.smooth hb hsize hm hc hP D.Q h).unique
    (odd_search D.smooth hm hc hP D.Q)

end ECSolve.Normalize
