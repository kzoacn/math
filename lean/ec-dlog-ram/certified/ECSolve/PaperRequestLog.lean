import ECSolve.PaperLiftedSearch

/-! Instrument the adaptive search itself. Each read returns its value and
one batch. Only the chosen continuation runs. -/
namespace ECSolve.PaperRate.LiftedSearch
open Primary TraceCRT.BinaryPT Normalize Normalize.Driver

variable {K α : Type*}

def readPlan (get : Request → K × Batch) : Driver.Plan K α → α × List (Request × Batch)
  | .done a => (a,[])
  | .read q next =>
    let x := get q
    let z := readPlan get (next x.1)
    (z.1,(q,x.2)::z.2)

theorem readPlan_spec (get : Request → K × Batch) (p : Driver.Plan K α) :
    let z := readPlan get p
    (z.1,z.2.map Prod.fst) = p.execute (fun q => (get q).1) ∧
    ∀ e ∈ z.2, e.2 = (get e.1).2 := by
  induction p with
  | done => simp [readPlan,Driver.Plan.execute]
  | read q next ih =>
    have h := ih (get q).1
    simp only [readPlan,Driver.Plan.execute,List.map_cons]
    rw [← h.1]
    exact ⟨rfl,fun e he => by
      rcases List.mem_cons.mp he with rfl|he
      · rfl
      exact h.2 e he⟩

theorem log_bound {q m : ℕ} (hm : m ≤ 2*(q+1)) :
    3 * Nat.clog 2 m + 3 ≤ overhead 4 (bitSpan q) := by
  let n := bitSpan q
  let a := 2 ^ ceilSqrt n
  have hc : Nat.clog 2 m ≤ n :=
    Nat.clog_le_of_le_pow ((Nat.le_succ m).trans (bitSpan_capacity hm).le)
  have hn : 1 < n := bitSpan_gt_one _
  have ha : n ≤ a^2 := (le_ceilSqrt_sq _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have hb : 2 ≤ a := by
    by_contra! h
    have := ha.trans (Nat.pow_le_pow_left (show a ≤ 1 by omega) 2)
    omega
  have hh : 4 ≤ a^2 := Nat.pow_le_pow_left hb 2
  change _ ≤ a^4
  nlinarith [Nat.mul_le_mul_right (a^2) hh]

def logged {W : WeierstrassCurve.Affine K} [Field K] [DecidableEq K]
    (P Q : W.Point) (d m : ℕ) (get : Chart.Input K → Request → K × Batch) :
    Normalize.Result × List Batch :=
  match hs : shortOrder P d with
  | some r => (⟨r,trial P Q r 0,[]⟩,[])
  | none =>
    let route := (shortOrder_none hs).route m Q
    let z := readPlan (get route.ready.input) (Driver.program K m)
    (deliver (select m P Q) (z.1,z.2.map Prod.fst),z.2.map Prod.snd)

def prefixes [Field K] (get : Chart.Input K → Request → K × Batch) (C : Chart.Input K) : Prefixes K :=
  ⟨fun n => (get C (.base n)).1,fun n => (get C (.mark n)).1⟩

variable [Field K] [DecidableEq K] {W : WeierstrassCurve.Affine K}

theorem logged_spec (P Q : W.Point) (d m : ℕ)
    (get : Chart.Input K → Request → K × Batch) :
    let z := logged P Q d m get
    z.1 = Normalize.search P Q d m (prefixes get) ∧
    z.2.length = z.1.requests.length ∧
    ∀ b ∈ z.2, ∃ C q, q ∈ z.1.requests ∧ b = (get C q).2 := by
  dsimp only
  unfold logged Normalize.search
  split
  · split <;> simp <;> grind
  next hs =>
    split
    · grind
    let C := ((shortOrder_none hs).route m Q).ready.input
    let z := readPlan (get C) (Driver.program K m)
    have he : (prefixes get C).get = fun q => (get C q).1 := by
      funext q; cases q <;> rfl
    change deliver _ (z.1,z.2.map Prod.fst) = deliver _ ((prefixes get C).run m) ∧
      (z.2.map Prod.snd).length = (z.2.map Prod.fst).length ∧
      ∀ b ∈ z.2.map Prod.snd, ∃ D q, q ∈ z.2.map Prod.fst ∧ b = (get D q).2
    refine ⟨?_,by simp,?_⟩
    · rw [Prefixes.run,he,← (readPlan_spec (get C) (Driver.program K m)).1]
    · intro b hb
      obtain ⟨e,h,rfl⟩ := List.mem_map.mp hb
      exact ⟨C,e.1,List.mem_map_of_mem h,(readPlan_spec _ _).2 e h⟩


abbrev Reader (D : CurveInput) :=
  Chart.Input (oddInput D).K → Request → (oddInput D).K × Batch

def room (D : CurveInput) :=
  TightDegree.poolSize (input D).B (input D).d ≤ (oddInput D).q

instance (D : CurveInput) : Decidable (room D) := by unfold room; infer_instance

theorem capacity' (D : CurveInput) : oddModulus D < (input D).B^(input D).d :=
  (Nat.lt_succ_self _).trans (input D).cap

/-- The column count determining the short-order cutoff can exceed the
number of digits used for the endpoint schedule. -/
def ComputesAt [Fintype K] (a : ℕ) (make : Chart.Input K → Prefixes K)
    {m Y d : ℕ} (hsize : m < Y^d) : Prop :=
  ∀ (C : Chart.Input K) (hd : C.curve.Δ ≠ 0) (_ : Long C.P) (hq : 9 ≤ Fintype.card K),
    m • C.P = 0 → m • C.Q hd = 0 → 12*a+6 < addOrderOf C.P →
      let wt := C.weights hq Y d m hsize
      Driver.Correct (make C) m (wt 0) (wt Chart.Input.second)

theorem search_mixed [Fintype K] {P : W.Point} {m Y d a : ℕ}
    {make : Chart.Input K → Prefixes K} (hd : W.Δ ≠ 0) (hb : Odd Y) (hsize : m < Y^d)
    (hm : Odd m) (hc : (m:K) ≠ 0) (hP : m • P = 0) (Q : W.Point)
    (ok : ComputesAt a make hsize) : Solved P Q m (Normalize.search P Q a m make) := by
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
  exact route.solved hm.pos hP (hf.run hm.pos hP (h.odd_search hd large.field hb hsize hm hc hP (route.kill hP)))

def width (D : CurveInput) :=
  ceilQuot (ceilSqrt (bitSpan D.q)) (input D).d * (input D).d

def loggedOdd (D : CurveInput) (get : Reader D) : Answer × List Batch :=
  let A := oddInput D
  if room D then
    let z := logged A.P A.Q (width D) (oddModulus D) get
    (z.1.pair,z.2)
  else (Bounds.finiteScan A (oddModulus D),[])

def run (D : CurveInput) (get : Reader D) : Answer × List Batch :=
  let z := loggedOdd D get
  (complete D (Count.annihilator D) z.1,z.2)

theorem run_spec (D : CurveInput) (get : Reader D)
    (ok : room D → ComputesAt (width D) (prefixes get) (capacity' D)) :
    let z := run D get
    Specification.correctPair D z.1.1 z.1.2 ∧
    z.2.length ≤ overhead 4 (bitSpan D.q) ∧
    ∀ b ∈ z.2, ∃ C q, Within (oddModulus D) q ∧ b = (get C q).2 := by
  let A := oddInput D
  let m := oddModulus D
  have hr : Ready A m := projected_ready D
  have ho : (loggedOdd D get).1 = projectedAnswer D ∧
      (loggedOdd D get).2.length ≤ overhead 4 (bitSpan D.q) ∧
      ∀ b ∈ (loggedOdd D get).2, ∃ C q, Within m q ∧ b = (get C q).2 := by
    unfold loggedOdd
    dsimp only
    split
    next h =>
      have sol := search_mixed A.smooth (input D).hb (capacity' D) hr.odd hr.cast hr.base A.Q (ok h)
      obtain ⟨he,hl,hb⟩ := logged_spec A.P A.Q (width D) m get
      rw [← he] at sol
      refine ⟨sol.unique (odd_search A.smooth hr.odd hr.cast hr.base A.Q),
        hl.trans_le (sol.overall.trans (log_bound (oddModulus_le D))),?_⟩
      intro b hmem
      obtain ⟨C,q,hq,eq⟩ := hb b hmem
      exact ⟨C,q,sol.within q hq,eq⟩
    · exact ⟨Bounds.finiteScan_eq hr, Nat.zero_le _, by simp⟩
  dsimp only [run]
  refine ⟨?_,ho.2⟩
  rw [ho.1]
  have hp := Algorithm.pair_correct D
  rw [Algorithm.run_eq] at hp
  exact hp

end ECSolve.PaperRate.LiftedSearch

namespace ECSolve.PaperRate.LiftedSearch
open Primary TraceCRT.BinaryPT Expand SizeRate ECIdentity.Rate Filter Real

theorem width_bound (D : CurveInput) : width D ≤ (input D).B * (input D).d := by
  let n := bitSpan D.q
  let g := ceilQuot (ceilSqrt n) (input D).d
  have hb : 2 ≤ Admissible.base (selector D.presentation.p) n := by
    apply le_trans _ (Admissible.base_bounds _ _).1
    unfold Tuned.base
    have : 0 < 2^ceilQuot n (ceilSqrt n) := by positivity
    omega
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb g))

theorem seed_room (D : CurveInput) (h : room D) : 2*(3*width D-1)+4 ≤ (oddInput D).q := by
  apply le_trans _ h
  let B := (input D).B
  let d := (input D).d
  have hd : 0 < d := (input D).hd
  have hb : 0 < B := (input D).hb.pos
  have hw : width D ≤ B*d := width_bound D
  have hs : B ≤ TightDegree.slotPower B d := by
    unfold TightDegree.slotPower
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) B).trans
      (Nat.le_mul_of_pos_left _ (by unfold TightDegree.coefficient; positivity))
  have ho : 5*(B*d) ≤ TightDegree.order B d := by
    unfold TightDegree.order
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    rw [mul_comm B d,← mul_assoc]
    exact Nat.mul_le_mul_left _ hs
  have hn := Nat.mul_pos hb hd
  apply le_trans _ (le_max_left _ _)
  change _ ≤ edgeScan B d (TightDegree.precision B d)
  have he : 0 < edgeSlots d := by unfold edgeSlots; omega
  have hh := Nat.le_mul_of_pos_right (TightDegree.precision B d+1) he
  unfold edgeScan scanCount nodeCount
  unfold TightDegree.precision at hh ⊢
  omega

theorem pool_mono {B C : ℕ} (h : B ≤ C) (d : ℕ) :
    TightDegree.poolSize B d ≤ TightDegree.poolSize C d := by
  unfold TightDegree.poolSize edgeScan scanCount nodeCount edgeDegree degreeLimit edgeShift
    shiftSize edgeExternal edgeH TightDegree.precision TightDegree.order TightDegree.slotPower
  gcongr

def poolCeiling (n : ℕ) :=
  TightDegree.poolSize (overhead 5 n * radixY (dimension n) n) (dimension n)

theorem ceiling_rate : ScaleRate poolCeiling (√12) := by
  have g : Growth (fun n => overhead 5 n * radixY (dimension n) n) dimension (√12)⁻¹ :=
    ⟨by positivity, mul_right (overhead_rate 5) (radix_rate tuning),
      fun _ => tuning.dim_pos, tuning.dim_over_scale⟩
  refine retag g.tight_pool ?_
  rw [← div_eq_mul_inv,div_eq_iff (by positivity),← sq,sq_sqrt (by norm_num)]

theorem room_eventually : ∀ᶠ q in atTop, ∀ D : CurveInput, D.q = q → room D := by
  filter_upwards [SizeRate.eventually_lt ceiling_rate.field zero_lt_one] with q hq
  rw [Real.rpow_one] at hq
  intro D he
  unfold room
  rw [oddInput_q]
  apply le_trans (pool_mono (Admissible.grouped_bounds (selector D.presentation.p)
    (bitSpan D.q)).2 (input D).d)
  change poolCeiling (bitSpan D.q) ≤ D.q
  rw [he]
  exact_mod_cast hq.le

/-- All calls to the exhaustive fallback have a uniformly bounded
short-order cutoff and trial length, independently of the presentation. -/
theorem fallback_bound : ∃ k, ∀ D : CurveInput, ¬room D →
    max 17 (12*oddModulus D+6) ≤ overhead k (bitSpan D.q) := by
  obtain ⟨q₀,hq⟩ := eventually_atTop.1 room_eventually
  refine ⟨max 17 (12*(2*(q₀+1))+6),fun D hn => ?_⟩
  have hq' : D.q < q₀ := lt_of_not_ge fun h => hn (hq D.q h D rfl)
  have hm := oddModulus_le D
  apply le_trans _ (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (Nat.one_lt_two_pow (small_pos (bitSpan_gt_one D.q)).ne') _))
  omega

end ECSolve.PaperRate.LiftedSearch

namespace ECSolve.PaperRate.LiftedSearch
open Primary TraceCRT.BinaryPT Normalize

private theorem two_trials (A : CurveInput) (m : ℕ) :
    ∃ t a u b, Trials A.P 0 (cutoff m) A.P (trial A.P 0 (cutoff m) A.P) t a ∧
      Trials A.P A.Q (Bounds.finiteScan A m).1 0 (Bounds.finiteScan A m).2 u b ∧
      t+a+u+b ≤ cutoff m*4 := by
  let r := (shortOrder A.P m).getD 0
  have hr : r ≤ cutoff m := by
    unfold r
    cases e : shortOrder A.P m with
    | none => exact Nat.zero_le _
    | some x => exact (shortOrder_some e).2.2
  obtain ⟨t,a,ht⟩ := trial_runs A.P 0 A.P (cutoff m)
  obtain ⟨u,b,hu⟩ := trial_runs A.P A.Q 0 r
  exact ⟨t,a,u,b,ht,hu,by have := ht.bound; have := hu.bound; omega⟩

/-- Both scans in the exceptional branch, with actual counts of point
comparisons and point additions. -/
theorem fallback_trials : ∃ k, ∀ D : CurveInput, ¬room D → ∀ get : Reader D,
    let A := oddInput D
    let m := oddModulus D
    let z := loggedOdd D get
    z.2 = [] ∧ ∃ t a u b,
      Trials A.P 0 (cutoff m) A.P (trial A.P 0 (cutoff m) A.P) t a ∧
      Trials A.P A.Q z.1.1 0 z.1.2 u b ∧ t+a+u+b ≤ overhead k (bitSpan D.q) := by
  obtain ⟨k,hk⟩ := fallback_bound
  refine ⟨k+2,fun D hn get => ?_⟩
  simp only [loggedOdd,ite_eq_right hn]
  obtain ⟨t,a,u,b,ht,hu,hc⟩ := two_trials (oddInput D) (oddModulus D)
  refine ⟨trivial,t,a,u,b,ht,hu,hc.trans ?_⟩
  have h₄ : 4 ≤ (2^ceilSqrt (bitSpan D.q))^2 :=
    Nat.pow_le_pow_left (Nat.one_lt_two_pow (small_pos (bitSpan_gt_one _)).ne') 2
  unfold overhead
  rw [pow_add]
  exact Nat.mul_le_mul (hk D hn) h₄

end ECSolve.PaperRate.LiftedSearch
