import ECSolve.PaperSphereDriver
import ECSolve.PaperFineReader

namespace ECSolve.FineDigits.Sphere
open ECIdentity.Digits ECIdentity.Support Primary TraceCRT.BinaryPT Normalize Normalize.Driver
open PaperRate PaperRate.LiftedSearch
variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

theorem support (C : Chart.Input K) (hd : C.curve.Δ ≠ 0) (hp : Long C.P)
    (hq : 9 ≤ Fintype.card K) {m Y d : ℕ} (hb : Odd Y) (hsize : m < Y^d)
    (hm : Odd m) (hc : (m:K) ≠ 0) (hP : m • C.P = 0) (hQ : m • C.Q hd = 0) :
    Detects C.P 0 (C.weights hq Y d m hsize 0) ∧
    Detects C.P (C.Q hd) (C.weights hq Y d m hsize Chart.Input.second) := by
  let w := digits Y d m hsize
  let h := Chart.Input.chosen_ok hq
  have hh : endpoint w (schedule w).length = m := (cut_end w).trans (number_digits hsize)
  have hu := (C.frame h).detects (C.regular h hd) (C.spans h) hp
    (a := endpoint w) (cut_zero _ _) (Chart.Input.increasing w) (Chart.Input.steps w hb)
    (by rw [hh];exact hm) (by rw [hh];exact hc) (by rw [hh];exact hP)
  have hz := hu 0 (by rw [map_zero,smul_zero])
  rw [map_zero] at hz
  have h₂ : (C.frame h).hom (C.regular h hd) (C.spans h) hp Chart.Input.second = C.Q hd := C.second_eq h hd hp
  have ht := hu Chart.Input.second (by rw [hh,h₂]; exact hQ)
  rw [h₂] at ht
  exact ⟨hz,ht⟩

variable {W : WeierstrassCurve.Affine K}
def Responds (B a : ℕ) (make : Chart.Input K → Prefixes K)
    {m Y d : ℕ} (hsize : m < Y^d) : Prop :=
  ∀ (C : Chart.Input K) (hd : C.curve.Δ ≠ 0) (_ : Long C.P) (hq : 9 ≤ Fintype.card K),
    m • C.P = 0 → m • C.Q hd = 0 → 12*a+6 < addOrderOf C.P →
      let wt := C.weights hq Y d m hsize
      Replies B a m (make C) (wt 0) (wt Chart.Input.second)

theorem search_mixed {P : W.Point} {m Y d a B : ℕ}
    {make : Chart.Input K → Prefixes K} (hd : W.Δ ≠ 0) (hb : Odd Y) (hsize : m < Y^d)
    (hm : Odd m) (hc : (m:K) ≠ 0) (hP : m • P = 0) (Q : W.Point)
    (hB : Odd B) (cap : m+1 ≤ B^a) (ok : Responds B a make hsize) : Solved P Q m (Normalize.search P Q a m make) := by
  rw [Normalize.search]
  split
  · exact short_solved ‹_› hm.pos hP Q
  rename_i hs
  have large := shortOrder_none hs
  have route := large.route m Q
  have ht := lt_of_le_of_lt (le_max_right 17 (12*a+6)) (large.order hm.pos hP)
  have h := route.ready
  have hf := ok h.input (h.smooth hd) h.base_long large.field
    ((h.base_kill m).mpr hP) ((h.mark_kill hd m).mpr (route.kill hP)) (by rwa [h.order])

  have h₀ := (h.base_kill m).mpr hP
  obtain ⟨h₁,h₂⟩ := support h.input (h.smooth hd) h.base_long large.field hb hsize hm hc
    h₀ ((h.mark_kill hd m).mpr (route.kill hP))
  have he := run hB cap hf hm.pos h₀ h₁ h₂
  exact route.solved hm.pos hP ⟨he.trace,h.certified hd he.certified,he.period_le,
    he.log,he.length,he.within⟩

theorem run_spec (D : CurveInput) (get : Reader D)
    (ok : room D → Responds (radix D) (width D) (prefixes get) (capacity' D)) :
    let z := LiftedSearch.run D get
    Specification.correctPair D z.1.1 z.1.2 ∧
    z.2.length ≤ overhead 4 (bitSpan D.q) ∧
    ∀ b ∈ z.2, ∃ C q, Within (oddModulus D) q ∧ b = (get C q).2 := by
  let A := oddInput D
  let m := oddModulus D
  have hr : Ready A m := projected_ready D
  have cap : m+1 ≤ radix D ^ width D := by rw [← capacity]; exact capacity' D
  have hB : Odd (radix D) := by
    have ho : Odd (radix D ^ width D) := by rw [← capacity]; exact (input D).hb.pow
    exact (Nat.odd_pow_iff (width_pos D).ne').mp ho
  have ho : (loggedOdd D get).1 = projectedAnswer D ∧
      (loggedOdd D get).2.length ≤ overhead 4 (bitSpan D.q) ∧
      ∀ b ∈ (loggedOdd D get).2, ∃ C q, Within m q ∧ b = (get C q).2 := by
    unfold loggedOdd
    dsimp only
    split
    next h =>
      have sol := search_mixed A.smooth (input D).hb (capacity' D) hr.odd hr.cast hr.base A.Q hB cap (ok h)
      obtain ⟨he,hl,hb⟩ := logged_spec A.P A.Q (width D) m get
      rw [← he] at sol
      refine ⟨sol.unique (odd_search A.smooth hr.odd hr.cast hr.base A.Q),
        hl.trans_le (sol.overall.trans (log_bound (oddModulus_le D))),?_⟩
      intro b hmem
      obtain ⟨C,q,hq,eq⟩ := hb b hmem
      exact ⟨C,q,sol.within q hq,eq⟩
    · exact ⟨Bounds.finiteScan_eq hr, Nat.zero_le _, by simp⟩
  dsimp only [LiftedSearch.run]
  refine ⟨?_,ho.2⟩
  rw [ho.1]
  have hp := Algorithm.pair_correct D
  rw [Algorithm.run_eq] at hp
  exact hp

end ECSolve.FineDigits.Sphere
