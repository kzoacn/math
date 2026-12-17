import ECSolve.TraceCRT

/-!
# Query schedule and integer ranges for trace reconstruction

The set of requests is independent of all replies and can itself be computed
from q. Width estimates apply even to a table of inconsistent residues.
-/

namespace ECSolve.TraceCRT

theorem scan_fst (q : ℕ) (f g : ℕ → ℕ) (k : ℕ) :
    (scan q f k).1 = (scan q g k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan, scan]
    dsimp only; rw [ih]
    split <;> simp only [ih]

/-- A request of index k is made precisely when this guard is true and
k lies in the outer loop. Computing it requires no local residues. -/
def asks (q k : ℕ) : Bool :=
  decide ((scan q (fun _ => 0) k).1 ≤ bound q) && usable q k

theorem asks_eq (q : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    asks q k = (decide ((scan q f k).1 ≤ bound q) && usable q k) := by
  rw [asks, scan_fst q _ f]

theorem asks_iff (q : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    asks q k = true ↔ (scan q f k).1 ≤ bound q ∧ usable q k = true := by
  rw [asks_eq q f, Bool.and_eq_true, decide_eq_true_eq]

theorem scan_step (q : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    scan q f (k+1) = if asks q k then
      ((scan q f k).1 * k, liftDigit (scan q f k).1 (scan q f k).2 k (f k) k)
    else scan q f k := by rw [scan, asks_eq q f]

/-- The order in which residues are requested. -/
def requests (q : ℕ) := (List.range (endpoint q + 1)).filter (asks q)

theorem mem_requests {q k : ℕ} : k ∈ requests q ↔ k ≤ endpoint q ∧ asks q k = true := by
  simp [requests]

theorem requests_nodup (q : ℕ) : (requests q).Nodup :=
  (List.nodup_range).filter _

theorem request_usable {q k : ℕ} (h : k ∈ requests q) :
    k ≤ endpoint q ∧ usable q k = true := by
  obtain ⟨hk, ha⟩ := mem_requests.mp h
  exact ⟨hk, ((asks_iff q id k).mp ha).2⟩

theorem scan_lower (q : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    2 ^ ((List.range k).filter (asks q)).length ≤ (scan q f k).1 := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan_step, List.range_succ, List.filter_append]
    by_cases h : asks q k = true
    · have hk := (usable_iff.mp ((asks_iff q f k).mp h).2).2.1
      simpa [h, pow_succ] using Nat.mul_le_mul ih hk.le
    · simpa [h] using ih

theorem bound_lt (q : ℕ) : bound q < 2 ^ (q.size + 2) := by
  unfold bound
  rw [pow_add]
  have h := Nat.lt_size_self q
  omega

/-- A linear bound in the bit length of q, including the last merge that
first brings the accumulated modulus strictly above the recovery threshold. -/
theorem requests_length (q : ℕ) : (requests q).length ≤ q.size + 2 := by
  suffices ∀ k, ((List.range k).filter (asks q)).length ≤ q.size + 2 from this _
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append]
    by_cases h : asks q k = true
    · have hs := (scan_lower q id k).trans ((asks_iff q id k).mp h).1
      have hlt : ((List.range k).filter (asks q)).length < q.size + 2 := by
        by_contra! hge
        exact (bound_lt q).not_ge
          ((Nat.pow_le_pow_right (by decide : 0 < 2) hge).trans hs)
      simpa [h] using (Nat.succ_le_of_lt hlt)
    · simpa [h] using ih

theorem scan_congr {q : ℕ} {f g : ℕ → ℕ} (h : ∀ k ∈ requests q, f k = g k)
    (j : ℕ) (hj : j ≤ endpoint q + 1) : scan q f j = scan q g j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [scan_step, scan_step, ih (by omega)]
    split
    next ht => rw [h j (mem_requests.mpr ⟨by omega, ht⟩)]
    next => rfl

theorem recover_congr {q : ℕ} {f g : ℕ → ℕ} (h : ∀ k ∈ requests q, f k = g k) :
    recover q f = recover q g :=
  congrArg Prod.snd (scan_congr h _ le_rfl)

/-- No correctness hypothesis for f is needed away from the actual calls. -/
theorem recover_requested {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (hn : n ≤ 2 * (Fintype.card K + 1)) (f : ℕ → ℕ)
    (hf : ∀ k ∈ requests (Fintype.card K), f k = n % k) :
    recover (Fintype.card K) f = n :=
  (recover_congr (g := fun k => n % k) hf).trans
    (recover_eq hn _ (fun _ _ _ _ => rfl))

theorem liftDigit_le (m x ℓ v k : ℕ) : liftDigit m x ℓ v k ≤ x + m * k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [liftDigit, Nat.mul_succ]
    (try dsimp only); split <;> omega

theorem liftDigit_lt {m x ℓ : ℕ} (hx : x < m) (hl : 0 < ℓ) (v : ℕ) :
    liftDigit m x ℓ v ℓ < m * ℓ := by
  cases ℓ with
  | zero => omega
  | succ ℓ =>
    rw [liftDigit]
    have hu := lift_lt hx (Nat.lt_succ_self ℓ)
    (try dsimp only); split
    · exact hu
    · exact (liftDigit_le _ _ _ _ _).trans_lt hu

theorem scan_range (q : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (scan q f k).2 < (scan q f k).1 ∧ (scan q f k).1 ≤ bound q * (k + 1) := by
  induction k with
  | zero => simp [scan, bound]; omega
  | succ k ih =>
    rw [scan_step]
    split
    next h =>
      obtain ⟨hsmall, hu⟩ := (asks_iff q f k).mp h
      exact ⟨liftDigit_lt ih.1 (usable_iff.mp hu).1.pos _, Nat.mul_le_mul hsmall (by omega)⟩
    next =>
      exact ⟨ih.1, ih.2.trans (Nat.mul_le_mul_left _ (by omega))⟩

#print axioms requests_length
#print axioms recover_requested
#print axioms scan_range

end ECSolve.TraceCRT
