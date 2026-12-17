import ECSolve.TraceReadCell

/-!
# Cost of symbolic arithmetic and binary powers

The width allows both the modulus and the initial linear polynomials.
At most four times that width suffices for every temporary value used as
an input to a dense operation in one cell multiplication.
-/

namespace ECSolve.TraceRead

variable {K : Type*} [Field K] {S : Surface K}

namespace Surface

def fee (S : Surface K) := 65536 * (S.width + 1) ^ 3

theorem fee_lower (S : Surface K) : 65536 ≤ S.fee := by
  unfold fee
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))

theorem fee_pos (S : Surface K) : 0 < S.fee := lt_of_lt_of_le (by decide) S.fee_lower

end Surface

namespace Dense

private theorem small_size (D : ℕ) : (D + 1)^2 ≤ (D + 1)^3 :=
  Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)

theorem small_add {p q : List K} {D : ℕ} (hp : p.length ≤ 4 * D) (hq : q.length ≤ 4 * D) :
    (add p q).cost ≤ 4096 * (D + 1)^3 := by
  have h : D + 1 ≤ (D + 1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos D) (show 1 ≤ 3 by decide)
  have := cost_add p q
  omega

theorem small_sub {p q : List K} {D : ℕ} (hp : p.length ≤ 4 * D) (hq : q.length ≤ 4 * D) :
    (sub p q).cost ≤ 4096 * (D + 1)^3 := by
  have h : D + 1 ≤ (D + 1)^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos D) (show 1 ≤ 3 by decide)
  have := cost_sub p q
  omega

theorem small_mul {p q : List K} {D : ℕ} (hp : p.length ≤ 4 * D) (hq : q.length ≤ 4 * D) :
    (mul p q).cost ≤ 4096 * (D + 1)^3 := by
  calc
    _ ≤ 32 * (8 * (D + 1))^2 :=
      (cost_mul p q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
    _ = 2048 * (D + 1)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul (by decide) (small_size D)

theorem small_rem [DecidableEq K] {p q : List K} {D : ℕ} (hp : p.length ≤ 4 * D)
    (hq : q.length ≤ 4 * D) : (rem p q).cost ≤ 4096 * (D + 1)^3 := by
  calc
    _ ≤ 100 * (4 * (D + 1)) * (4 * (D + 1)) :=
      (cost_rem p q).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
    _ = 1600 * (D + 1)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul (by decide) (small_size D)

end Dense

namespace Cell

theorem small_a (p : Cell S) : p.a.length ≤ 4 * S.width :=
  p.ha.trans (Nat.le_mul_of_pos_left _ (by decide))

theorem small_b (p : Cell S) : p.b.length ≤ 4 * S.width :=
  p.hb.trans (Nat.le_mul_of_pos_left _ (by decide))

theorem cost_add (p q : Cell S) : (p + q).cost ≤ p.cost + q.cost + S.fee := by
  have ha := Dense.small_add p.small_a q.small_a
  have hb := Dense.small_add p.small_b q.small_b
  have hl := S.fee_lower
  change (add p q).cost ≤ _
  simp only [add, Surface.fee] at hl ⊢
  omega

theorem cost_sub (p q : Cell S) : (p - q).cost ≤ p.cost + q.cost + S.fee := by
  have ha := Dense.small_sub p.small_a q.small_a
  have hb := Dense.small_sub p.small_b q.small_b
  have hl := S.fee_lower
  change (sub p q).cost ≤ _
  simp only [sub, Surface.fee] at hl ⊢
  omega

variable [DecidableEq K]

theorem cost_mul (p q : Cell S) : (p * q).cost ≤ p.cost + q.cost + S.fee := by
  let c := [S.W.a₆, S.W.a₄, S.W.a₂, 1]
  let d := [S.W.a₃, S.W.a₁]
  let ac := Dense.mul p.a q.a
  let bd := Dense.mul p.b q.b
  let ad := Dense.mul p.a q.b
  let bc := Dense.mul p.b q.a
  let r := Dense.mul bd.val c
  let s := Dense.mul bd.val d
  let u := Dense.add ac.val r.val
  let t := Dense.add ad.val bc.val
  let v := Dense.sub t.val s.val
  have hw := S.width_bound
  have hg : S.g.length ≤ 4 * S.width := by unfold Surface.width; omega
  have hc : c.length ≤ 4 * S.width := by change 4 ≤ _; omega
  have hd : d.length ≤ 4 * S.width := by change 2 ≤ _; omega
  have hb : bd.val.length ≤ 2 * S.width :=
    (Dense.length_mul _ _).trans ((Nat.add_le_add p.hb q.hb).trans (two_mul _).symm.le)
  have hbd : bd.val.length ≤ 4 * S.width := by omega
  have hr : r.val.length ≤ 4 * S.width := (Dense.length_mul _ _).trans (by
    change bd.val.length + 4 ≤ _; omega)
  have hs : s.val.length ≤ 4 * S.width := (Dense.length_mul _ _).trans (by
    change bd.val.length + 2 ≤ _; omega)
  have lam {f g : List K} (hf : f.length ≤ S.width) (hg : g.length ≤ S.width) :
      (Dense.mul f g).val.length ≤ 4 * S.width := (Dense.length_mul _ _).trans (by omega)
  have ha : ac.val.length ≤ 4 * S.width := lam p.ha q.ha
  have hx : ad.val.length ≤ 4 * S.width := lam p.ha q.hb
  have hy : bc.val.length ≤ 4 * S.width := lam p.hb q.ha
  have hu : u.val.length ≤ 4 * S.width :=
    (Dense.length_add _ _).le.trans (max_le ha hr)
  have ht : t.val.length ≤ 4 * S.width :=
    (Dense.length_add _ _).le.trans (max_le hx hy)
  have hv : v.val.length ≤ 4 * S.width :=
    (Dense.length_sub _ _).le.trans (max_le ht hs)
  have h₁ := Dense.small_mul p.small_a q.small_a
  have h₂ := Dense.small_mul p.small_b q.small_b
  have h₃ := Dense.small_mul p.small_a q.small_b
  have h₄ := Dense.small_mul p.small_b q.small_a
  have h₅ := Dense.small_mul hbd hc
  have h₆ := Dense.small_mul hbd hd
  have h₇ := Dense.small_add ha hr
  have h₈ := Dense.small_add hx hy
  have h₉ := Dense.small_sub ht hs
  have h₁₀ := Dense.small_rem hu hg
  have h₁₁ := Dense.small_rem hv hg
  have hl := S.fee_lower
  change p.cost + q.cost + ac.cost + bd.cost + ad.cost + bc.cost + r.cost + s.cost +
    u.cost + t.cost + v.cost + (Dense.rem u.val S.g).cost + (Dense.rem v.val S.g).cost + 45 ≤ _
  unfold Surface.fee at hl ⊢
  simp only [u,t,v,r,s,ac,bd,ad,bc] at h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ ⊢
  omega

theorem cost_test (p : Cell S) : p.test.cost ≤ p.cost + S.fee := by
  have hg : S.g.length ≤ S.width := Nat.le_add_right _ _
  have h₁ := Dense.cost_vanishes S.hg hg p.ha
  have h₂ := Dense.cost_vanishes S.hg hg p.hb
  have hl := S.fee_lower
  simp only [test, Surface.fee] at hl ⊢
  omega

/-- Exactly one squaring and at most one further multiplication per bit. -/
def powers (p : Cell S) : ℕ → ℕ → Cell S
  | 0, _ => 1
  | i+1, n =>
    let t := powers p i (n / 2)
    let u := t.load * t.load
    let v := if n % 2 = 0 then u else u * p.load
    v.charge (t.cost + 12)

def power (p : Cell S) (n : ℕ) := (p.powers n.size n).charge (p.cost + 2*n.size + 2)

theorem ev_powers {L : Type*} [Field L] [Algebra K L] (P : Sample S L) (p : Cell S)
    (i n : ℕ) (h : n < 2 ^ i) : ev P (p.powers i n) = ev P p ^ n := by
  induction i generalizing n with
  | zero =>
    have : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    simp [this, powers]
  | succ i ih =>
    rw [pow_succ] at h
    have ht := ih (n / 2) (by omega)
    simp only [powers, ev_charge]
    split
    next he =>
      rw [ev_mul, ev_load, ht, ← pow_add]
      congr 1
      omega
    next he =>
      rw [ev_mul, ev_mul, ev_load, ev_load, ht, ← pow_add, ← pow_succ]
      congr 1
      omega

@[simp] theorem ev_power {L : Type*} [Field L] [Algebra K L] (P : Sample S L)
    (p : Cell S) (n : ℕ) : ev P (p.power n) = ev P p ^ n :=
  ev_powers P p _ n (Nat.lt_size_self n)

theorem cost_powers (p : Cell S) (i n : ℕ) :
    (p.powers i n).cost ≤ 3 + i * (2 * S.fee + 15) := by
  induction i generalizing n with
  | zero => simp only [powers, zero_mul, add_zero]; exact le_rfl
  | succ i ih =>
    have ht := ih (n / 2)
    have hu := cost_mul (p.powers i (n/2)).load (p.powers i (n/2)).load
    have hv := cost_mul ((p.powers i (n/2)).load * (p.powers i (n/2)).load) p.load
    rw [powers, Nat.succ_mul i]
    split <;> simp only [charge, load] at hu hv ⊢ <;> omega

theorem cost_power (p : Cell S) (n : ℕ) :
    (p.power n).cost ≤ p.cost + (3 * n.size + 1) * S.fee := by
  have ht := cost_powers p n.size n
  have hl := S.fee_lower
  simp only [power, charge]
  nlinarith [Nat.mul_le_mul_left n.size hl]

end Cell
end ECSolve.TraceRead
