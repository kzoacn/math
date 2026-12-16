import ECIdentity.Witness

/-!
# Weighted interval queries as a relation on finite transcripts

The rules record only questions that are actually asked. A query records
the upper endpoint, in order of occurrence. A zero or nonzero test is made
on the whole sum, regardless of how the sum was obtained. No rule asks for
the unknown order, chooses an answer by minimizing over hits, or requires a
comparison with a hidden index.

All the search relations take values in Prop. This file gives existence,
uniqueness, correctness and query bounds for transcripts. The cost of an
individual sum and the construction of the geometric input are separate
questions.
-/

namespace ECIdentity.Search

open Finset ECIdentity.Support

section Trajectories

variable {H : ℕ → Prop} {a b i j k M U V : ℕ} {xs ys : List ℕ}

/-- Capped doubling. A positive reply ends the trajectory immediately. -/
inductive Grow (H : ℕ → Prop) (M : ℕ) : ℕ → List ℕ → ℕ → Prop where
  | stop {j : ℕ} (hit : H (min (2 ^ j) M)) :
      Grow H M j [min (2 ^ j) M] (min (2 ^ j) M)
  | more {j : ℕ} {xs : List ℕ} {V : ℕ} (miss : ¬ H (min (2 ^ j) M)) (tail : Grow H M (j + 1) xs V) :
      Grow H M j (min (2 ^ j) M :: xs) V

theorem Grow.unique (p : Grow H M j xs U) (q : Grow H M j ys V) :
    xs = ys ∧ U = V := by
  induction p generalizing ys V with
  | stop hit =>
    cases q with
    | stop => exact ⟨rfl, rfl⟩
    | more miss _ => exact (miss hit).elim
  | more miss _ ih =>
    cases q with
    | stop hit => exact (miss hit).elim
    | more _ tail =>
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

/-- Existence follows from the first positive reply alone. At later bounds
the same predicate may again be false. -/
theorem Grow.first (miss : ∀ l < k, ¬ H (min (2 ^ l) M)) (hit : H (min (2 ^ k) M)) :
    ∃ xs, Grow H M 0 xs (min (2 ^ k) M) ∧ xs.length = k + 1 ∧
      ∀ t ∈ xs, t ≤ M := by
  suffices aux : ∀ n j : ℕ, j + n = k →
      ∃ xs, Grow H M j xs (min (2 ^ k) M) ∧ xs.length = n + 1 ∧
        ∀ t ∈ xs, t ≤ M from aux k 0 (Nat.zero_add _)
  intro n
  induction n with
  | zero =>
    intro j h
    have : j = k := by omega
    subst j
    exact ⟨_, .stop hit, rfl, by simp⟩
  | succ n ih =>
    intro j h
    obtain ⟨xs, tail, hlen, hmax⟩ := ih (j + 1) (by omega)
    refine ⟨_, .more (miss j (by omega)) tail, by simp [hlen], ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact min_le_right _ _
    · exact hmax _ ht

/-- The endpoints carry a negative and a positive reply already. The only
new questions are at strict midpoints. The output is the final left endpoint. -/
inductive Bisect (H : ℕ → Prop) : ℕ → ℕ → List ℕ → ℕ → Prop where
  | adjacent {a : ℕ} : Bisect H a (a + 1) [] a
  | lower {a b : ℕ} {xs : List ℕ} {i : ℕ} (wide : a + 1 < b) (hit : H ((a+b) / 2))
      (tail : Bisect H a ((a+b) / 2) xs i) :
      Bisect H a b (((a+b) / 2) :: xs) i
  | upper {a b : ℕ} {xs : List ℕ} {i : ℕ} (wide : a + 1 < b) (miss : ¬ H ((a+b) / 2))
      (tail : Bisect H ((a+b) / 2) b xs i) :
      Bisect H a b (((a+b) / 2) :: xs) i

theorem Bisect.unique (p : Bisect H a b xs i) (q : Bisect H a b ys j) :
    xs = ys ∧ i = j := by
  induction p generalizing ys j with
  | adjacent =>
    cases q with
    | adjacent => exact ⟨rfl, rfl⟩
    | lower wide _ _ | upper wide _ _ => omega
  | lower wide hit _ ih =>
    cases q with
    | adjacent => omega
    | lower _ _ tail =>
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩
    | upper _ miss _ => exact (miss hit).elim
  | upper wide miss _ ih =>
    cases q with
    | adjacent => omega
    | lower _ hit _ => exact (miss hit).elim
    | upper _ _ tail =>
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

/-- Width at most 2^k permits at most k additional probes. -/
theorem Bisect.exists_bounded (H : ℕ → Prop) (hab : a < b) (width : b - a ≤ 2 ^ k) :
    ∃ xs i, Bisect H a b xs i ∧ xs.length ≤ k := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero] at width
    have : b = a + 1 := by omega
    subst b
    exact ⟨_, _, .adjacent, le_rfl⟩
  | succ k ih =>
    by_cases he : b = a + 1
    · subst b
      exact ⟨_, _, .adjacent, Nat.zero_le _⟩
    rw [pow_succ] at width
    by_cases hm : H ((a+b) / 2)
    · obtain ⟨ys, i, tail, hlen⟩ :=
        ih (a := a) (b := (a+b) / 2) (by omega) (by omega)
      exact ⟨_, i, .lower (by omega) hm tail, Nat.succ_le_succ hlen⟩
    · obtain ⟨ys, i, tail, hlen⟩ :=
        ih (a := (a+b) / 2) (b := b) (by omega) (by omega)
      exact ⟨_, i, .upper (by omega) hm tail, Nat.succ_le_succ hlen⟩

theorem Bisect.boundary (p : Bisect H a b xs i) (ha : ¬ H a) (hb : H b) :
    a ≤ i ∧ i < b ∧ ¬ H i ∧ H (i + 1) ∧ ∀ t ∈ xs, a < t ∧ t < b := by
  induction p with
  | adjacent => exact ⟨le_rfl, Nat.lt_succ_self _, ha, hb, by simp⟩
  | lower wide hit _ ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih ha hit
    refine ⟨h1, by omega, h3, h4, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · omega
    · have := h5 t ht
      omega
  | upper wide miss _ ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih miss hb
    refine ⟨by omega, h2, h3, h4, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · omega
    · have := h5 t ht
      omega

end Trajectories

section Answers

variable {G : Type*} [AddGroup G] {P Q : G} {i : ℕ}

/-- The answer is either a proof of absence encoded by none or the least
nonnegative hit, with its bound. -/
def Valid (P Q : G) : Option ℕ → Prop
  | none => ¬ ∃ i : ℕ, i • P = Q
  | some i => i < addOrderOf P ∧ i • P = Q ∧ ∀ j : ℕ, j • P = Q → i ≤ j

theorem valid_hit (hi : i < addOrderOf P) (hit : i • P = Q) : Valid P Q (some i) := by
  refine ⟨hi, hit, ?_⟩
  intro j hj
  by_contra h
  have hj' : j < addOrderOf P := by omega
  have : i = j := nsmul_injOn_Iio_addOrderOf (x := P) hi hj' (hit.trans hj.symm)
  omega

theorem Valid.unique {z z' : Option ℕ} (p : Valid P Q z) (q : Valid P Q z') :
    z = z' := by
  cases z <;> cases z' <;> simp only [Valid] at p q
  · rfl
  · exact (p ⟨_, q.2.1⟩).elim
  · exact (q ⟨_, p.2.1⟩).elim
  · exact congrArg some (le_antisymm (p.2.2 _ q.2.1) (q.2.2 _ p.2.1))

end Answers

section Probes

variable {A : Type*} [AddCommMonoid A]
variable {G : Type*} [AddGroup G] {P Q : G} {w : ℕ → A} {M r r' : ℕ}
variable {xs ys xs' ys' : List ℕ}

def Positive (w : ℕ → A) (U : ℕ) : Prop := (∑ i ∈ Icc 1 U, w i) ≠ 0

def Initial (w : ℕ → A) (U : ℕ) : Prop := (∑ i ∈ range U, w i) ≠ 0

/-- One positive-interval query uses one prefix after the weight at zero
has been obtained once. In particular the subtraction precedes the test. -/
theorem positive_as_difference {B : Type*} [AddCommGroup B] (w : ℕ → B) (U : ℕ) :
    Positive w U ↔ (∑ i ∈ range (U + 1), w i) - w 0 ≠ 0 := by
  have he : Ico 1 (U+1) = Icc 1 U := by
    ext a
    simp only [mem_Ico, mem_Icc]
    omega
  have hs := sum_range_add_sum_Ico w (show 1 ≤ U+1 by omega)
  rw [sum_range_one, he, add_comm] at hs
  rw [← hs, add_sub_cancel_right]
  rfl

/-- First bracket a positive multiple, then locate the least such multiple.
The zero lower endpoint is the empty interval and needs no query. -/
def OrderStage (w : ℕ → A) (M : ℕ) (xs ys : List ℕ) (r : ℕ) : Prop :=
  ∃ V i, Grow (Positive w) M 0 xs V ∧ Bisect (Positive w) 0 V ys i ∧ r = i + 1

theorem OrderStage.unique (p : OrderStage w M xs ys r) (q : OrderStage w M xs' ys' r') :
    xs = xs' ∧ ys = ys' ∧ r = r' := by
  obtain ⟨V, i, hu, hv, rfl⟩ := p
  obtain ⟨V', i', hu', hv', rfl⟩ := q
  obtain ⟨rfl, rfl⟩ := hu.unique hu'
  obtain ⟨rfl, rfl⟩ := hv.unique hv'
  exact ⟨rfl, rfl, rfl⟩

/-- The actual order controls both lengths even for a loose annihilator. -/
theorem order_stage (hw : Detects P 0 w) (hM : 0 < M) (hkill : M • P = 0) :
    ∃ xs ys, OrderStage w M xs ys (addOrderOf P) ∧
      xs.length = Nat.clog 2 (addOrderOf P) + 1 ∧
      ys.length ≤ Nat.clog 2 (addOrderOf P) ∧
      (∀ t ∈ xs, t ≤ M) ∧ ∀ t ∈ ys, t ≤ M := by
  let k := Nat.clog 2 (addOrderOf P)
  let V := min (2 ^ k) M
  obtain ⟨_, hskip, ⟨hlow, hhigh⟩, hsum, hn, _⟩ := first_doubling hw hM hkill
  have hp : Positive w V := by
    unfold Positive
    rw [hsum]
    exact hn
  obtain ⟨xs, pg, gx, gmax⟩ := Grow.first (H := Positive w) (M := M) (k := k)
    (fun l hl h => h (hskip l hl)) hp
  have hlow' : addOrderOf P ≤ V := hlow
  have hhigh' : V < 2 * addOrderOf P := hhigh
  have hcap : V ≤ M := min_le_right _ _
  have width : V - 0 ≤ 2 ^ k := by rw [Nat.sub_zero]; exact min_le_left _ _
  obtain ⟨ys, i, pb, bys⟩ := Bisect.exists_bounded (Positive w) (by omega) width
  obtain ⟨_, hi, hi0, hi1, him⟩ := pb.boundary (by simp [Positive]) hp
  have hz : (∑ j ∈ Icc 1 i, w j) = 0 := not_not.mp hi0
  have heq := (order_boundary_iff hw (show i + 1 < 2 * addOrderOf P by omega)).mp ⟨hz, hi1⟩
  exact ⟨xs, ys, ⟨V, i, pg, pb, heq.symm⟩, gx, bys, gmax,
    fun t ht => le_trans (him t ht).2.le hcap⟩

/-- The full-period test is always asked first. On a negative reply no
further question is permitted. -/
inductive TargetStage (w : ℕ → A) (r : ℕ) : List ℕ → Option ℕ → Prop where
  | absent (miss : ¬ Initial w r) : TargetStage w r [r] none
  | present {xs : List ℕ} {i : ℕ} (hit : Initial w r)
      (tail : Bisect (Initial w) 0 r xs i) : TargetStage w r (r :: xs) (some i)

theorem TargetStage.unique {z z' : Option ℕ}
    (p : TargetStage w r xs z) (q : TargetStage w r xs' z') :
    xs = xs' ∧ z = z' := by
  cases p with
  | absent miss =>
    cases q with
    | absent => exact ⟨rfl, rfl⟩
    | present hit _ => exact (miss hit).elim
  | present hit tail =>
    cases q with
    | absent miss => exact (miss hit).elim
    | present _ tail' =>
      obtain ⟨rfl, rfl⟩ := tail.unique tail'
      exact ⟨rfl, rfl⟩

theorem target_stage (hw : Detects P Q w) (hr : 0 < addOrderOf P) :
    ∃ zs z, TargetStage w (addOrderOf P) zs z ∧ Valid P Q z ∧
      zs.length ≤ Nat.clog 2 (addOrderOf P) + 1 ∧
      (∀ t ∈ zs, t ≤ addOrderOf P) ∧ (z = none → zs = [addOrderOf P]) := by
  by_cases hp : Initial w (addOrderOf P)
  · have width : addOrderOf P - 0 ≤ 2 ^ Nat.clog 2 (addOrderOf P) :=
      by rw [Nat.sub_zero]; exact Nat.le_pow_clog (by decide) _
    obtain ⟨xs, i, pb, hlen⟩ := Bisect.exists_bounded (Initial w) hr width
    obtain ⟨_, hi, hi0, hi1, him⟩ := pb.boundary (by simp [Initial]) hp
    have hz : (∑ j ∈ range i, w j) = 0 := not_not.mp hi0
    have hit := (prefix_boundary_iff hw hi).mp ⟨hz, hi1⟩
    refine ⟨_, _, .present hp pb, valid_hit hi hit, Nat.succ_le_succ hlen, ?_, by simp⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact le_rfl
    · exact (him t ht).2.le
  · exact ⟨_, _, .absent hp, fun h => hp ((full_period_iff hw hr).mpr h),
      by simp, by simp, fun _ => rfl⟩

end Probes

/-- Questions in chronological order within each of the three successive
stages, and the two replies returned by the stages. -/
structure Transcript where
  growth : List ℕ
  refinement : List ℕ
  period : ℕ
  target : List ℕ
  result : Option ℕ

section Transcripts

variable {A G : Type*} [AddCommMonoid A] [AddGroup G]
variable {P Q : G} {w₀ w : ℕ → A} {M : ℕ} {d d' : Transcript}

/-- Only the two families of weights and the supplied bound are visible
to the rules. In particular, the second search uses the output of the first. -/
def Trace (w₀ w : ℕ → A) (M : ℕ) (d : Transcript) : Prop :=
  OrderStage w₀ M d.growth d.refinement d.period ∧ TargetStage w d.period d.target d.result

theorem Trace.unique (p : Trace w₀ w M d) (q : Trace w₀ w M d') : d = d' := by
  rcases d with ⟨xs, ys, r, zs, z⟩
  rcases d' with ⟨xs', ys', r', zs', z'⟩
  change OrderStage w₀ M xs ys r ∧ TargetStage w r zs z at p
  change OrderStage w₀ M xs' ys' r' ∧ TargetStage w r' zs' z' at q
  obtain ⟨rfl, rfl, rfl⟩ := p.1.unique q.1
  obtain ⟨rfl, rfl⟩ := p.2.unique q.2
  rfl

/-- The amplitudes of the nonzero weights do not enter the guarantees. -/
structure Certified (P Q : G) (M : ℕ) (d : Transcript) : Prop where
  period : d.period = addOrderOf P
  result : Valid P Q d.result
  growthLength : d.growth.length = Nat.clog 2 d.period + 1
  refinementLength : d.refinement.length ≤ Nat.clog 2 d.period
  targetLength : d.target.length ≤ Nat.clog 2 d.period + 1
  absent : d.result = none → d.target = [d.period]
  growthBound : ∀ t ∈ d.growth, t ≤ M
  refinementBound : ∀ t ∈ d.refinement, t ≤ M
  targetBound : ∀ t ∈ d.target, t ≤ d.period
  queries : d.growth.length + d.refinement.length + d.target.length ≤
    3 * Nat.clog 2 d.period + 2
  overall : 3 * Nat.clog 2 d.period + 2 ≤ 3 * Nat.clog 2 M + 2

/-- The existential statement is over transcripts satisfying the local
rules alone. Every such transcript has the specified result and cost. -/
theorem weighted_trajectory (hw₀ : Detects P 0 w₀) (hw : Detects P Q w)
    (hM : 0 < M) (hkill : M • P = 0) :
    (∃! d, Trace w₀ w M d) ∧ ∀ d, Trace w₀ w M d → Certified P Q M d := by
  have hr := addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨M, hM, hkill⟩)
  have hk := Nat.clog_mono_right 2 (addOrderOf_le_of_nsmul_eq_zero hM hkill)
  obtain ⟨xs, ys, ord, hx, hy, bx, bys⟩ := order_stage hw₀ hM hkill
  obtain ⟨zs, z, tgt, val, hz, bz, ha⟩ := target_stage hw hr
  let d : Transcript := ⟨xs, ys, addOrderOf P, zs, z⟩
  have tr : Trace w₀ w M d := ⟨ord, tgt⟩
  refine ⟨⟨d, tr, fun _ h => h.unique tr⟩, ?_⟩
  intro e he
  rw [he.unique tr]
  exact ⟨rfl, val, hx, hy, hz, ha, bx, bys, bz, by dsimp [d]; omega, by dsimp [d]; omega⟩

end Transcripts

/-- Abstract specialization to the cleared net expressions. All geometric
assumptions remain explicit in Witness.Data. -/
theorem net_trajectory {A R S G : Type*} [AddCommGroup A] [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [AddCommGroup G] (L : Witness.Data A R S G) (u : A) :
    let w₀ := fun i : ℕ => Witness.mass L (i • L.e)
    let w := fun i : ℕ => Witness.mass L (i • L.e - u)
    (∃! d, Trace w₀ w (L.a L.n) d) ∧
      ∀ d, Trace w₀ w (L.a L.n) d → Certified (L.π L.e) (L.π u) (L.a L.n) d := by
  have hw₀ : Detects (L.π L.e) 0 (fun i : ℕ => Witness.mass L (i • L.e)) := by
    simpa using Witness.on_orbit L 0
  exact weighted_trajectory hw₀ (Witness.on_orbit L u) L.positive (L.kills L.e)

/-- Separate index groups and generic coordinate rings can be used for
the order query and the target query, as in the rank-one and rank-two
applications. Only the images of the respective first columns must agree. -/
theorem two_net_trajectory {A₀ R₀ A R S G : Type*}
    [AddCommGroup A₀] [CommRing R₀] [IsDomain R₀]
    [AddCommGroup A] [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [AddCommGroup G]
    (L₀ : Witness.Data A₀ R₀ S G) (L : Witness.Data A R S G) (u : A)
    (same : L₀.π L₀.e = L.π L.e) :
    let w₀ := fun i : ℕ => Witness.mass L₀ (i • L₀.e)
    let w := fun i : ℕ => Witness.mass L (i • L.e - u)
    (∃! d, Trace w₀ w (L₀.a L₀.n) d) ∧
      ∀ d, Trace w₀ w (L₀.a L₀.n) d → Certified (L₀.π L₀.e) (L.π u) (L₀.a L₀.n) d := by
  have hw₀ : Detects (L₀.π L₀.e) 0 (fun i : ℕ => Witness.mass L₀ (i • L₀.e)) := by
    simpa using Witness.on_orbit L₀ 0
  have hw := Witness.on_orbit L u
  rw [← same] at hw
  exact weighted_trajectory hw₀ hw L₀.positive (L₀.kills L₀.e)

section Components

variable {G : Type*} [AddCommGroup G] {P Q : G} {m n i : ℕ}
variable {x y z : Option ℕ}

/-- Equality can be tested jointly on the two projections. No finite-group
hypothesis is required for this step. -/
theorem projected_hit_iff (co : Nat.Coprime m n) :
    i • P = Q ↔ i • (n • P) = n • Q ∧ i • (m • P) = m • Q := by
  constructor
  · intro eq
    rw [smul_comm i n, smul_comm i m, eq]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hn, hm⟩
    have hm' : m • (i • P - Q) = 0 := by
      rw [smul_sub, smul_comm m i, hm, sub_self]
    have hn' : n • (i • P - Q) = 0 := by
      rw [smul_sub, smul_comm n i, hn, sub_self]
    have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hm')
      (addOrderOf_dvd_of_nsmul_eq_zero hn')
    rw [co.gcd_eq_one] at hd
    exact sub_eq_zero.mp (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd))

/-- The actual projected point orders can be strictly smaller than the
two factors. Their product is the actual point order. -/
theorem projected_periods (co : Nat.Coprime m n) (hp : (m*n) • P = 0) :
    let s := addOrderOf (n • P)
    let t := addOrderOf (m • P)
    s ∣ m ∧ t ∣ n ∧ s.Coprime t ∧ addOrderOf P = s * t := by
  have hm : addOrderOf (n • P) ∣ m :=
    addOrderOf_dvd_of_nsmul_eq_zero (by rw [← mul_smul, hp])
  have hn : addOrderOf (m • P) ∣ n :=
    addOrderOf_dvd_of_nsmul_eq_zero (by rw [← mul_smul, Nat.mul_comm n m, hp])
  have hcop := Nat.Coprime.of_dvd hm hn co
  refine ⟨hm, hn, hcop, Nat.dvd_antisymm ?_ ?_⟩
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, projected_hit_iff co, smul_zero, smul_zero]
    exact ⟨addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_mul_right _ _),
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_mul_left _ _)⟩
  · exact hcop.mul_dvd_of_dvd_of_dvd (addOrderOf_smul_dvd n) (addOrderOf_smul_dvd m)

/-- The CRT relation uses residues modulo projected point orders. A missing
solution in either component rules out a solution before any recombination. -/
inductive Merge (s t : ℕ) : Option ℕ → Option ℕ → Option ℕ → Prop where
  | leftMiss (y : Option ℕ) : Merge s t none y none
  | rightMiss (x : Option ℕ) : Merge s t x none none
  | both {i j k : ℕ} (bound : k < s * t)
      (res₁ : k ≡ i [MOD s]) (res₂ : k ≡ j [MOD t]) :
      Merge s t (some i) (some j) (some k)

theorem Merge.exists_of_coprime {s t : ℕ} (spos : 0 < s) (tpos : 0 < t)
    (co : Nat.Coprime s t) (x y : Option ℕ) : ∃ z, Merge s t x y z := by
  cases x with
  | none => exact ⟨_, .leftMiss y⟩
  | some i =>
    cases y with
    | none => exact ⟨_, .rightMiss _⟩
    | some j =>
      let u := Nat.chineseRemainder co i j
      exact ⟨some u.val, .both (Nat.chineseRemainder_lt_mul co i j spos.ne' tpos.ne')
        u.property.1 u.property.2⟩

theorem merge_valid (co : Nat.Coprime m n) (hp : (m*n) • P = 0)
    (hx : Valid (n • P) (n • Q) x) (hy : Valid (m • P) (m • Q) y)
    (h : Merge (addOrderOf (n • P)) (addOrderOf (m • P)) x y z) :
    Valid P Q z := by
  cases h with
  | leftMiss =>
    rintro ⟨i, hi⟩
    exact hx ⟨i, ((projected_hit_iff co).mp hi).1⟩
  | rightMiss =>
    rintro ⟨i, hi⟩
    exact hy ⟨i, ((projected_hit_iff co).mp hi).2⟩
  | both bound res₁ res₂ =>
    have hper := (projected_periods co hp).2.2.2
    refine valid_hit (by rwa [hper]) ((projected_hit_iff co).mpr ⟨?_, ?_⟩)
    · exact (nsmul_eq_nsmul_iff_modEq.mpr res₁).trans hx.2.1
    · exact (nsmul_eq_nsmul_iff_modEq.mpr res₂).trans hy.2.1

/-- Binary composition can be applied twice to three pairwise coprime
factors. Components with point order one require no special CRT convention. -/
theorem coprime_merge (hm : 0 < m) (hn : 0 < n) (co : Nat.Coprime m n)
    (hp : (m*n) • P = 0) (hx : Valid (n • P) (n • Q) x)
    (hy : Valid (m • P) (m • Q) y) :
    let s := addOrderOf (n • P)
    let t := addOrderOf (m • P)
    (∃! z, Merge s t x y z) ∧ ∀ z, Merge s t x y z → Valid P Q z := by
  obtain ⟨hs, ht, hst, _⟩ := projected_periods co hp
  have hvalid := fun z => merge_valid (z := z) co hp hx hy
  obtain ⟨z, hz⟩ := Merge.exists_of_coprime
    (Nat.pos_of_dvd_of_pos hs hm) (Nat.pos_of_dvd_of_pos ht hn) hst x y
  exact ⟨⟨z, hz, fun u hu => (hvalid u hu).unique (hvalid z hz)⟩, hvalid⟩

end Components

section ThreeComponents

variable {G : Type*} [AddCommGroup G] {P Q : G}
variable {a b c : ℕ} {x y z : Option ℕ}

def MergeThree (r s t : ℕ) (x y z out : Option ℕ) : Prop :=
  ∃ u, Merge r s x y u ∧ Merge (r*s) t u z out

/-- Apply the binary theorem to the three projections of one input. -/
theorem three_components (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    (hp : (a*b*c) • P = 0)
    (hx : Valid ((b*c) • P) ((b*c) • Q) x) (hy : Valid ((a*c) • P) ((a*c) • Q) y)
    (hz : Valid ((a*b) • P) ((a*b) • Q) z) :
    let r := addOrderOf ((b*c) • P)
    let s := addOrderOf ((a*c) • P)
    let t := addOrderOf ((a*b) • P)
    addOrderOf P = r * s * t ∧
    (∃! out, MergeThree r s t x y z out) ∧
    ∀ out, MergeThree r s t x y z out → Valid P Q out := by
  have hp' : (a*b) • (c • P) = 0 := by rw [← mul_smul, hp]
  have co := hac.mul_left hbc
  have per := (projected_periods hab hp').2.2.2
  have finalPer := (projected_periods co hp).2.2.2
  simp only [mul_smul b c, mul_smul a c] at hx hy ⊢
  obtain ⟨⟨u, hu, huni⟩, hvalid⟩ := coprime_merge ha hb hab hp' hx hy
  have outer := coprime_merge (Nat.mul_pos ha hb) hc co hp (hvalid u hu) hz
  rw [per] at outer finalPer
  obtain ⟨⟨out, hout, huniq⟩, hcert⟩ := outer
  refine ⟨finalPer, ⟨out, ⟨u, hu, hout⟩, ?_⟩, ?_⟩
  · rintro out' ⟨u', hu', hout'⟩
    rw [huni _ hu'] at hout'
    exact huniq _ hout'
  · rintro out' ⟨u', hu', hout'⟩
    rw [huni _ hu'] at hout'
    exact hcert _ hout'

end ThreeComponents

section PowerComponents

/-!
The following lemmas concern the mathematical digit equation. They use no
algorithm for a single digit. For the manuscript the radix is 2 or the field
characteristic. Primality is not needed for these identities.
-/

variable {G : Type*} [AddCommGroup G] {P Q : G} {l b k u d d' : ℕ}

/-- The point used after projecting to the first k digits has order l^k. -/
theorem level_order (hl : 0 < l) (ord : addOrderOf P = l^b) (hk : k ≤ b) :
    addOrderOf (l^(b-k) • P) = l^k := by
  have hd : l^(b-k) ∣ addOrderOf P := by
    rw [ord]
    exact pow_dvd_pow _ (Nat.sub_le _ _)
  rw [addOrderOf_nsmul_of_dvd (Nat.pow_pos hl).ne' hd, ord,
    Nat.pow_div (Nat.sub_le _ _) hl, Nat.sub_sub_self hk]

/-- A proposed digit at position k after the lower digits have value u. -/
def Digit (P Q : G) (l b k u d : ℕ) : Prop :=
  l^(b-1-k) • (Q - u • P) = d • (l^(b-1) • P)

theorem digit_iff (hk : k < b) :
    Digit P Q l b k u d ↔
      (u + l^k*d) • (l^(b-(k+1)) • P) = l^(b-(k+1)) • Q := by
  have he : b - 1 - k = b - (k+1) := by omega
  have hpow : l^k * l^(b-(k+1)) = l^(b-1) := by
    rw [← pow_add, show k + (b - (k+1)) = b-1 by omega]
  rw [Digit, he, smul_sub, smul_comm _ u, sub_eq_iff_eq_add', add_nsmul,
    mul_nsmul, ← mul_smul (l^k) (l^(b-(k+1))), hpow, eq_comm]

theorem digit_unique (hl : 0 < l) (ord : addOrderOf P = l^b) (hk : k < b)
    (hd : d < l) (hd' : d' < l) (h : Digit P Q l b k u d) (h' : Digit P Q l b k u d') :
    d = d' := by
  have ho : addOrderOf (l^(b-1) • P) = l := by
    simpa using level_order hl ord (show 1 ≤ b by omega)
  exact nsmul_injOn_Iio_addOrderOf (x := l^(b-1) • P)
    (show d < addOrderOf _ by rwa [ho]) (show d' < addOrderOf _ by rwa [ho])
    (Eq.trans (Eq.symm h) h')

/-- Reachable partial replies, including the initial annihilation test. -/
inductive Level (P Q : G) (l b : ℕ) : ℕ → ℕ → Prop where
  | start (zero : l^b • Q = 0) : Level P Q l b 0 0
  | step {k u d : ℕ} (prior : Level P Q l b k u) (next : k < b)
      (small : d < l) (eqn : Digit P Q l b k u d) :
      Level P Q l b (k+1) (u + l^k*d)

theorem Level.invariant (p : Level P Q l b k u) :
    k ≤ b ∧ u < l^k ∧ u • (l^(b-k) • P) = l^(b-k) • Q := by
  induction p with
  | start h => simp [h]
  | @step k u d _ hk hd eqn ih =>
    have hm := Nat.mul_le_mul_left (l^k) hd
    change l^k * (d+1) ≤ l^k * l at hm
    rw [Nat.mul_succ] at hm
    refine ⟨hk, ?_, (digit_iff hk).mp eqn⟩
    rw [pow_succ]
    omega

/-- Every global witness has exactly these lower digits. -/
theorem Level.residue (p : Level P Q l b k u) (hl : 0 < l)
    (ord : addOrderOf P = l^b) {x : ℕ} (hit : x • P = Q) : u = x % l^k := by
  obtain ⟨hk, hu, hs⟩ := p.invariant
  have heq : u • (l^(b-k) • P) = x • (l^(b-k) • P) := by
    rw [hs, smul_comm x, hit]
  rw [nsmul_eq_nsmul_iff_modEq, level_order hl ord hk, Nat.ModEq, Nat.mod_eq_of_lt hu] at heq
  exact heq

/-- If a solution exists, every reachable prefix of fewer than b digits can
be extended. This supplies the contrapositive used at a failed digit. -/
theorem Level.next_of_hit (p : Level P Q l b k u) (hl : 0 < l)
    (ord : addOrderOf P = l^b) (hk : k < b) {x : ℕ} (hit : x • P = Q) :
    ∃ d < l, Digit P Q l b k u d := by
  refine ⟨(x / l^k) % l, Nat.mod_lt _ hl, (digit_iff hk).mpr ?_⟩
  have he : u + l^k * ((x / l^k) % l) = x % l^(k+1) := by
    rw [p.residue hl ord hit, pow_succ]
    simpa only [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] using
      Nat.mod_add_div (x % (l^k*l)) (l^k)
  have ho := level_order hl ord (show k+1 ≤ b from hk)
  rw [he, ← ho, mod_addOrderOf_nsmul, smul_comm x, hit]

/-- A component answer is allowed only at the initial rejection, a digit
with no possible extension, or after b valid digits. -/
inductive PowerReply (P Q : G) (l b : ℕ) : Option ℕ → Prop where
  | rejected (bad : l^b • Q ≠ 0) : PowerReply P Q l b none
  | missing {k u : ℕ} (prior : Level P Q l b k u) (next : k < b)
      (miss : ¬ ∃ d < l, Digit P Q l b k u d) : PowerReply P Q l b none
  | complete {u : ℕ} (last : Level P Q l b b u) : PowerReply P Q l b (some u)

theorem PowerReply.valid {z : Option ℕ} (p : PowerReply P Q l b z)
    (hl : 0 < l) (ord : addOrderOf P = l^b) : Valid P Q z := by
  cases p with
  | rejected bad =>
    rintro ⟨x, hit⟩
    apply bad
    rw [← hit, smul_comm _ x, ← ord, addOrderOf_nsmul_eq_zero, smul_zero]
  | missing prior next miss =>
    rintro ⟨x, hit⟩
    exact miss (prior.next_of_hit hl ord next hit)
  | complete last =>
    obtain ⟨_, hu, eqn⟩ := last.invariant
    exact valid_hit (by rwa [ord]) (by simpa using eqn)

theorem power_component (Q : G) (hl : 0 < l) (ord : addOrderOf P = l^b) :
    (∃! z, PowerReply P Q l b z) ∧ ∀ z, PowerReply P Q l b z → Valid P Q z := by
  have alternatives : ∀ k ≤ b, PowerReply P Q l b none ∨ ∃ u, Level P Q l b k u := by
    intro k
    induction k with
    | zero =>
      intro _
      by_cases h : l^b • Q = 0
      · exact .inr ⟨_, .start h⟩
      · exact .inl (.rejected h)
    | succ k ih =>
      intro hk
      rcases ih (by omega) with no | ⟨u, p⟩
      · exact .inl no
      by_cases h : ∃ d < l, Digit P Q l b k u d
      · obtain ⟨d, hd, h⟩ := h
        exact .inr ⟨_, .step p hk hd h⟩
      · exact .inl (.missing p hk h)
  have hex : ∃ z, PowerReply P Q l b z := by
    rcases alternatives b le_rfl with no | ⟨_, yes⟩
    · exact ⟨_, no⟩
    · exact ⟨_, .complete yes⟩
  obtain ⟨z, hz⟩ := hex
  exact ⟨⟨z, hz, fun _ h => (h.valid hl ord).unique (hz.valid hl ord)⟩,
    fun _ h => h.valid hl ord⟩

end PowerComponents

/-- Combined arithmetic statement for two prime powers and a coprime
remainder. Exponent zero permits a missing power component. The hypotheses
on the two weights concern only the projection to the remainder. The final
CRT uses the period returned by the transcript.

This is a theorem about abstract records and digit equations. It does not
construct the weights, implement the order-prime subproblem or bound the
bit cost of obtaining a digit or an interval sum. -/
theorem mixed_components {G A : Type*} [AddCommGroup G] [AddCommMonoid A]
    {P Q : G} {w₀ w : ℕ → A} {l p a b M : ℕ}
    (hl : l.Prime) (hp : p.Prime) (hM : 0 < M)
    (hab : Nat.Coprime (l^a) (p^b)) (haM : Nat.Coprime (l^a) M)
    (hbM : Nat.Coprime (p^b) M) (kill : (l^a * p^b * M) • P = 0)
    (hw₀ : Detects ((l^a * p^b) • P) 0 w₀)
    (hw : Detects ((l^a * p^b) • P) ((l^a * p^b) • Q) w) :
    let P₁ := (p^b * M) • P
    let Q₁ := (p^b * M) • Q
    let P₂ := (l^a * M) • P
    let Q₂ := (l^a * M) • Q
    let P₃ := (l^a * p^b) • P
    let Q₃ := (l^a * p^b) • Q
    ∃ i ≤ a, ∃ j ≤ b, addOrderOf P₁ = l^i ∧ addOrderOf P₂ = p^j ∧
      (∃! x, PowerReply P₁ Q₁ l i x) ∧
      (∃! y, PowerReply P₂ Q₂ p j y) ∧
      (∃! d, Trace w₀ w M d) ∧
      ∀ x y d, PowerReply P₁ Q₁ l i x → PowerReply P₂ Q₂ p j y → Trace w₀ w M d →
        Certified P₃ Q₃ M d ∧ addOrderOf P = l^i * p^j * d.period ∧
        (∃! out, MergeThree (l^i) (p^j) d.period x y d.result out) ∧
        ∀ out, MergeThree (l^i) (p^j) d.period x y d.result out → Valid P Q out := by
  have kill₁ : l^a • ((p^b * M) • P) = 0 := by
    rw [← mul_smul, ← Nat.mul_assoc, kill]
  have kill₂ : p^b • ((l^a * M) • P) = 0 := by
    rw [← mul_smul, ← Nat.mul_assoc, Nat.mul_comm (p^b) (l^a), kill]
  have kill₃ : M • ((l^a * p^b) • P) = 0 := by
    rw [← mul_smul, Nat.mul_comm M, kill]
  obtain ⟨i, hi, ho₁⟩ := (Nat.dvd_prime_pow hl).mp (addOrderOf_dvd_of_nsmul_eq_zero kill₁)
  obtain ⟨j, hj, ho₂⟩ := (Nat.dvd_prime_pow hp).mp (addOrderOf_dvd_of_nsmul_eq_zero kill₂)
  obtain ⟨one, v₁⟩ := power_component ((p^b * M) • Q) hl.pos ho₁
  obtain ⟨two, v₂⟩ := power_component ((l^a * M) • Q) hp.pos ho₂
  obtain ⟨three, v₃⟩ := weighted_trajectory hw₀ hw hM kill₃
  refine ⟨i, hi, j, hj, ho₁, ho₂, one, two, three, ?_⟩
  intro x y d hx hy hd
  have cert := v₃ d hd
  refine ⟨cert, ?_⟩
  have combined := three_components (Nat.pow_pos hl.pos) (Nat.pow_pos hp.pos) hM
    hab haM hbM kill (v₁ _ hx) (v₂ _ hy) cert.result
  simpa only [ho₁, ho₂, cert.period] using combined

#print axioms Grow.unique
#print axioms Grow.first
#print axioms Bisect.unique
#print axioms Bisect.exists_bounded
#print axioms Bisect.boundary
#print axioms valid_hit
#print axioms Valid.unique
#print axioms positive_as_difference
#print axioms OrderStage.unique
#print axioms order_stage
#print axioms TargetStage.unique
#print axioms target_stage
#print axioms Trace.unique
#print axioms weighted_trajectory
#print axioms net_trajectory
#print axioms two_net_trajectory
#print axioms projected_hit_iff
#print axioms projected_periods
#print axioms Merge.exists_of_coprime
#print axioms merge_valid
#print axioms coprime_merge
#print axioms three_components
#print axioms level_order
#print axioms digit_iff
#print axioms digit_unique
#print axioms Level.invariant
#print axioms Level.residue
#print axioms Level.next_of_hit
#print axioms PowerReply.valid
#print axioms power_component
#print axioms mixed_components

end ECIdentity.Search
