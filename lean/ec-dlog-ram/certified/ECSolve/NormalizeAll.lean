import ECSolve.NormalizeRoute
import ECSolve.NormalizeDriver

/-!
# A uniform search on original curves

The callback receives only the normalized chart. Its correctness is used
on the large-order branch, where the column bound, field-size bound, and
both annihilator equations have been proved. The output is the order of
the original base and the least nonnegative logarithm or none.
-/

namespace ECSolve.Normalize
open WeierstrassCurve WeierstrassCurve.Affine ECIdentity.Search

structure Result where
  period : ℕ
  answer : Option ℕ
  requests : List Driver.Request
  deriving DecidableEq, Repr

def deliver (u : Mode) (z : Transcript × List Driver.Request) : Result :=
  ⟨z.1.period, u.answer z.1.period z.1.result, z.2⟩

/-- The last two fields charge every prefix read, including the initial
read for subtraction. Costs within an individual prefix are separate. -/
structure Solved {G : Type*} [AddGroup G] (P Q : G) (m : ℕ) (r : Result) : Prop where
  period : r.period = addOrderOf P
  period_le : r.period ≤ m
  valid : Valid P Q r.answer
  within : ∀ q ∈ r.requests, Driver.Within m q
  length : r.requests.length ≤ 3 * Nat.clog 2 r.period + 3
  overall : r.requests.length ≤ 3 * Nat.clog 2 m + 3

variable {K : Type*} [Field K] [DecidableEq K] {W : Affine K} {P Q : W.Point}
    {b d m : ℕ} {make : Chart.Input K → Driver.Prefixes K}

/-- The point scans and the query driver are executable in the coefficient
field. No cardinality computation or order oracle occurs here. -/
def search (P Q : W.Point) (d m : ℕ) (make : Chart.Input K → Driver.Prefixes K) : Result :=
  match hs : shortOrder P d with
  | some r => ⟨r,trial P Q r 0,[]⟩
  | none =>
    let route := (shortOrder_none hs).route m Q
    deliver (select m P Q) ((make route.ready.input).run m)

theorem short_solved {r : ℕ} (hs : shortOrder P d = some r)
    (hm : 0 < m) (hP : m • P = 0) (Q : W.Point) :
    Solved P Q m ⟨r,trial P Q r 0,[]⟩ :=
  ⟨(shortOrder_some hs).1, (shortOrder_some hs).1.le.trans
    (addOrderOf_le_of_nsmul_eq_zero hm hP), trial_valid hs Q, by simp,
    Nat.zero_le _, Nat.zero_le _⟩

theorem Route.solved {u : Mode} (h : Route P Q m u) (hm : 0 < m) (hP : m • P = 0)
    {w₀ w : ℕ → K} {z : Transcript × List Driver.Request}
    (run : Driver.Executed P (u.point P Q) m w₀ w z) : Solved P Q m (deliver u z) := by
  have c := run.certified
  refine ⟨c.period,run.period_le,h.recover hm hP _ _ c.period c.result,run.within,?_,run.length⟩
  change z.2.length ≤ 3 * Nat.clog 2 z.1.period + 3
  rw [run.log]
  simp only [Driver.calls,List.length_cons,List.length_append,List.length_map]
  have ht := c.queries
  omega

variable [Fintype K]

/-- A callback need only realize the two bounded prefix families, on
charts meeting exactly the geometric hypotheses for the column method. -/
def Computes (make : Chart.Input K → Driver.Prefixes K) (hsize : m < b^d) : Prop :=
  ∀ (C : Chart.Input K) (hd : C.curve.Δ ≠ 0) (_ : Long C.P) (hq : 9 ≤ Fintype.card K),
    m • C.P = 0 → m • C.Q hd = 0 → 12*d+6 < addOrderOf C.P →
      let wt := C.weights hq b d m hsize
      Driver.Correct (make C) m (wt 0) (wt Chart.Input.second)

theorem Ready.execute (h : Ready P Q) (hd : W.Δ ≠ 0) (hq : 9 ≤ Fintype.card K)
    (hb : Odd b) (hsize : m < b^d) (hm : Odd m) (hc : (m:K) ≠ 0)
    (hP : m • P = 0) (hQ : m • Q = 0) (hord : 12*d+6 < addOrderOf P)
    (ok : Computes make hsize) :
    let wt := h.input.weights hq b d m hsize
    Driver.Executed P Q m (wt 0) (wt Chart.Input.second) ((make h.input).run m) := by
  have hf := ok h.input (h.smooth hd) h.base_long hq
    ((h.base_kill m).mpr hP) ((h.mark_kill hd m).mpr hQ) (by rwa [h.order])
  exact hf.run hm.pos hP (h.odd_search hd hq hb hsize hm hc hP hQ)

/-- No restriction on Q, the size of K, or the order of P. A base
annihilator coprime to the characteristic is the endpoint input. -/
theorem search_correct (hd : W.Δ ≠ 0) (hb : Odd b) (hsize : m < b^d)
    (hm : Odd m) (hc : (m:K) ≠ 0) (hP : m • P = 0) (Q : W.Point)
    (ok : Computes make hsize) : Solved P Q m (search P Q d m make) := by
  rw [search]
  split
  · exact short_solved ‹_› hm.pos hP Q
  rename_i hs
  have large := shortOrder_none hs
  have route := large.route m Q
  have ht := lt_of_le_of_lt (le_max_right 17 (12*d+6)) (large.order hm.pos hP)
  exact route.solved hm.pos hP
    (route.ready.execute hd large.field hb hsize hm hc hP (route.kill hP) ht ok)

end ECSolve.Normalize
