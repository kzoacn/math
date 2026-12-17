import ECIdentity.Search

/-!
# Executable prime-power lifting with exact order recovery

Only the projected base is assumed to be killed by the given prime
power. The digit routine is called on arbitrary targets and need only
recover genuine small multiples. Every candidate digit is checked.
-/

namespace ECSolve.Primary

open ECIdentity.Search

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {l a b k : ℕ} {P Q : G} {guess : G → G → ℕ}

/-- The first register stops changing at the true exponent. -/
def orderScan (l : ℕ) (P : G) : ℕ → ℕ × G
  | 0 => (0,P)
  | j+1 =>
    let s := orderScan l P j
    (if s.2 = 0 then s.1 else j+1, l • s.2)

theorem orderScan_snd (l : ℕ) (P : G) (k : ℕ) : (orderScan l P k).2 = l^k • P := by
  induction k with
  | zero => simp [orderScan]
  | succ k ih => simp only [orderScan,ih,pow_succ',mul_smul]

theorem orderScan_le (l : ℕ) (P : G) (k : ℕ) : (orderScan l P k).1 ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [orderScan]
    split <;> omega

theorem orderScan_min (hl : 1 < l) (ord : addOrderOf P = l^b) (k : ℕ) :
    (orderScan l P k).1 = min b k := by
  induction k with
  | zero => simp [orderScan]
  | succ k ih =>
    simp only [orderScan,ih,orderScan_snd,← addOrderOf_dvd_iff_nsmul_eq_zero,ord,
      Nat.pow_dvd_pow_iff_le_right hl]
    split <;> omega

theorem orderScan_correct (hl : l.Prime) (hP : l^a • P = 0) :
    addOrderOf P = l^(orderScan l P a).1 := by
  obtain ⟨b,hb,ord⟩ := (Nat.dvd_prime_pow hl).mp (addOrderOf_dvd_of_nsmul_eq_zero hP)
  rw [orderScan_min hl.one_lt ord,min_eq_left hb,← ord]

/-- Only genuine multiples at a base of order exactly l constrain the answer. -/
def DigitRule (l : ℕ) (guess : G → G → ℕ) : Prop :=
  ∀ R, addOrderOf R = l → ∀ d < l, guess R (d • R) = d

def advance (l b : ℕ) (P Q : G) (guess : G → G → ℕ) (k u : ℕ) : Option ℕ :=
  let R := l^(b-1) • P
  let T := l^(b-1-k) • (Q - u • P)
  let d := guess R T % l
  if T = d • R then some (u + l^k * d) else none

def levels (l b : ℕ) (P Q : G) (guess : G → G → ℕ) : ℕ → Option ℕ
  | 0 => if l^b • Q = 0 then some 0 else none
  | k+1 => (levels l b P Q guess k).bind (advance l b P Q guess k)

theorem levels_bound (hl : 0 < l) (P Q : G) (b k : ℕ) (guess : G → G → ℕ)
    {u : ℕ} (hu : levels l b P Q guess k = some u) : u < l^k := by
  induction k generalizing u with
  | zero =>
    rw [levels] at hu
    split at hu
    · rw [← Option.some.inj hu,pow_zero]
      exact zero_lt_one
    contradiction
  | succ k ih =>
    rw [levels] at hu
    cases e : levels l b P Q guess k with
    | none => simp [e] at hu
    | some v =>
      simp only [e,Option.bind_some,advance] at hu
      split at hu
      · have hv := ih e
        obtain rfl := Option.some.inj hu
        rw [pow_succ]
        exact (Nat.add_lt_add_right hv _).trans_le (by
          rw [Nat.add_comm,← Nat.mul_succ]
          exact Nat.mul_le_mul_left _ (Nat.mod_lt _ hl))
      contradiction

private def Reach (P Q : G) (l b k : ℕ) : Option ℕ → Prop
  | none => PowerReply P Q l b none
  | some u => Level P Q l b k u

theorem levels_reply (hl : 0 < l) (ord : addOrderOf P = l^b)
    (rule : DigitRule l guess) (Q : G) :
    PowerReply P Q l b (levels l b P Q guess b) := by
  have h : ∀ k ≤ b, Reach P Q l b k (levels l b P Q guess k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [levels]
      split
      next hz => exact Level.start hz
      next hn => exact PowerReply.rejected hn
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      rw [levels]
      cases e : levels l b P Q guess k with
      | none =>
        rw [e] at hprev
        exact hprev
      | some u =>
        rw [e] at hprev
        change Level P Q l b k u at hprev
        rw [Option.bind_some,advance]
        (try dsimp only); split
        next htest => exact Level.step hprev hk (Nat.mod_lt _ hl) htest
        next htest =>
          apply PowerReply.missing hprev hk
          rintro ⟨d,hd,he⟩
          have hb : addOrderOf (l^(b-1) • P) = l := by
            simpa using level_order hl ord (show 1 ≤ b by omega)
          unfold Digit at he
          apply htest
          rw [he,rule _ hb d hd,Nat.mod_eq_of_lt hd]
  have hs := h b le_rfl
  cases e : levels l b P Q guess b with
  | none => rw [e] at hs; exact hs
  | some u => rw [e] at hs; exact PowerReply.complete hs

/-- The result contains the actual order, including when there is no solution. -/
def solvePower (l a : ℕ) (P Q : G) (guess : G → G → ℕ) : ℕ × Option ℕ :=
  let b := (orderScan l P a).1
  (l^b,levels l b P Q guess b)

theorem solvePower_correct (hl : l.Prime) (hP : l^a • P = 0) (Q : G)
    (rule : DigitRule l guess) :
    let ans := solvePower l a P Q guess
    ans.1 = addOrderOf P ∧ Valid P Q ans.2 ∧
      ∃ b ≤ a, ans.1 = l^b ∧ PowerReply P Q l b ans.2 := by
  have ho := orderScan_correct hl hP
  have hr := levels_reply hl.pos ho rule Q
  exact ⟨ho.symm,(power_component Q hl.pos ho).2 _ hr,
    _,orderScan_le l P a,rfl,hr⟩

def parityDigit (_ Q : G) : ℕ := if Q = 0 then 0 else 1

omit [DecidableEq G] in
theorem base_nonzero {l : ℕ} (hl : 1 < l) (ho : addOrderOf P = l) : P ≠ 0 := by
  intro he
  rw [he,addOrderOf_zero] at ho
  exact hl.ne ho

theorem parity_rule : DigitRule 2 (parityDigit (G := G)) := by
  intro R hR d hd
  have hn := base_nonzero (by decide : 1 < 2) hR
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> simp [parityDigit,hn]

theorem solve_two (hP : 2^a • P = 0) (Q : G) :
    let ans := solvePower 2 a P Q parityDigit
    ans.1 = addOrderOf P ∧ Valid P Q ans.2 ∧
      ∃ b ≤ a, ans.1 = 2^b ∧ PowerReply P Q 2 b ans.2 :=
  solvePower_correct Nat.prime_two hP Q parity_rule

end ECSolve.Primary
