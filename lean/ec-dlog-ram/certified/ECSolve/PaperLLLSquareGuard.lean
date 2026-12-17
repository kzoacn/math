import ECSolve.PaperLLLSquarePositive

namespace ECSolve.Gaussian.Gram.RatForm.PolyInput
open BinaryEC.Duplication Integral LLL FineDigits PaperRate TraceCRT.BinaryPT
variable {d : ℕ}

theorem decay_lower (k : ℕ) :
    1 / (2:ℝ)^(8*k) ≤ ‖decay k‖ := by
  rw [decay_norm,neg_mul,Real.exp_neg,one_div,inv_le_inv₀ (by positivity) (by positivity)]
  calc
    _ ≤ Real.exp ((4*k:ℕ) * (1:ℝ)) := by
      rw [Real.exp_le_exp]
      push_cast
      nlinarith [Real.pi_lt_four]
    _ = _ := Real.exp_natCast_mul _ _
    _ ≤ ((2:ℝ)^2)^(4*k) :=
      pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_three]) _
    _ = _ := by rw [← pow_mul,← mul_assoc]; rfl

def guardPrec (t k b : ℕ) := t + 2 + 8*k + 8*k + b

theorem restore_bound {t k b : ℕ} {r s a z : ℂ}
    (hs : 1/(2:ℝ)^(8*k) ≤ ‖s‖) (ha : ‖s*a‖ ≤ 2^b)
    (hr : ‖s-r‖ ≤ 1/(2:ℝ)^guardPrec t k b)
    (hz : ‖z-s*a‖ ≤ 1/(2:ℝ)^guardPrec t k b) :
    ‖z/r-a‖ ≤ 1/(2:ℝ)^t := by
  have he : 1/(2:ℝ)^guardPrec t k b ≤ 1/(2:ℝ)^(8*k+1) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by unfold guardPrec; omega))
  have hl : 1/(2:ℝ)^(8*k+1) ≤ ‖r‖ := by
    have hm : 1/(2:ℝ)^(8*k) = 2*(1/(2:ℝ)^(8*k+1)) := by rw [pow_succ]; field_simp
    linarith [norm_sub_norm_le s r]
  have hb : ‖a‖ ≤ (2:ℝ)^(8*k+b) := by
    rw [norm_mul] at ha
    have hm := (mul_le_mul_of_nonneg_right hs (norm_nonneg a)).trans ha
    rw [one_div,inv_mul_le_iff₀ (by positivity)] at hm
    rw [pow_add]
    exact hm
  have hp := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/2^(8*k+1)) hl
  rw [div_sub' (norm_pos_iff.mp hp),norm_div,div_le_iff₀ hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (s*a) _).trans
  rw [← sub_mul,norm_mul]
  apply (add_le_add hz (mul_le_mul hr hb (norm_nonneg _) (by positivity))).trans
  apply le_trans (b := 2 * (1/(2:ℝ)^guardPrec t k b * 2^(8*k+b)))
  · rw [two_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))) le_rfl
  · unfold guardPrec
    simp only [pow_add]
    field_simp
    norm_num

variable (X : PolyInput d)

def shifted (k : ℕ) : PolyInput d := { X with c := X.c + k }

theorem shifted_G (k : ℕ) (x : Vec d) : (X.shifted k).G x = X.G x + k := by
  simp [G,shifted,parent,add_assoc]

theorem shifted_value (k : ℕ) :
    (X.shifted k).value = decay k * X.value := by
  rw [value,value,← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [shifted_G,add_comm,decay_add,mul_assoc]
  rfl

def guarded (t k : ℕ) :=
  let p := guardPrec t k (massBits X.A)
  let s := realDecay p k
  let z := (X.shifted k).evaluate p
  (z.1/s,z.2/s)

theorem guarded_eq (t k : ℕ) :
    let p := guardPrec t k (massBits X.A)
    toC (X.guarded t k) = toC ((X.shifted k).evaluate p) / (realDecay p k : ℂ) := by
  intro p
  rw [div_eq_mul_inv,← Rat.cast_inv]
  unfold guarded
  dsimp only
  rw [div_eq_mul_inv,div_eq_mul_inv]
  generalize (realDecay (guardPrec t k (massBits X.A)) (k:ℚ))⁻¹ = s
  apply Complex.ext <;> simp [toC,p]

theorem guarded_error (t k : ℕ) (ht : PositiveImag (period X.A))
    (hs : ∀ i j, X.C i j = X.C j i) (hg : ∀ x, 0 ≤ X.G x + k) :
    ‖toC (X.guarded t k) - X.value‖ ≤ 1/(2:ℝ)^t := by
  have hm (x) : 0 ≤ (X.shifted k).G x := by rw [shifted_G]; exact hg x
  rw [guarded_eq]
  apply restore_bound (b := massBits X.A) (decay_lower k)
  · rw [← shifted_value,value_eq (X.shifted k) ht,norm_mul,decay_norm]
    apply le_trans _ ((X.shifted k).value_norm ht)
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le)
      (by exact_mod_cast (X.shifted k).minimum_nonneg ht hm)
  · simpa using decay_error (guardPrec t k (massBits X.A)) (k:ℚ) (by positivity)
  · rw [← shifted_value]
    exact (X.shifted k).evaluate_error _ ht hs hm

theorem integer_error (t : ℕ)
    (ha : Summable fun x : BinaryEC.Duplication.Lattice d => ‖decay (X.G (embed x))‖)
    (hs : ∀ i j, X.C i j = X.C j i)
    (hg : ∀ z : BinaryEC.Duplication.Lattice d, 0 ≤ X.G (embed z)) :
    ‖toC (X.guarded t ⌈X.guard⌉₊) - X.value‖ ≤ 1/(2:ℝ)^t := by
  have ht := X.positive_of_summable ha
  apply X.guarded_error t _ ht hs
  intro x
  exact (X.guard_nonneg ht hg x).trans (add_le_add_right (by exact_mod_cast Nat.le_ceil X.guard) _)

def guardedCharge (t k : ℕ) :=
  let p := guardPrec t k (massBits X.A)
  (X.shifted k).charge p + (50+p)^6

theorem guarded_low {h m g : ℕ → ℕ → ℕ} (hh : Low h) (hm : Low m) (hg : Low g) (k : ℕ) :
    ∃ c, ∀ p n, 1 < n → ∀ {r : ℕ}, r ≤ k * ceilSqrt n → ∀ (Y : PolyInput r) (t a : ℕ),
      PositiveImag (period Y.A) → (∀ i j, Y.C i j = Y.C j i) → (∀ x, 0 ≤ Y.G x + a) →
      Y.Source (h p n) → t ≤ m p n → a ≤ g p n →
      ‖toC (Y.guarded t a) - Y.value‖ ≤ 1/(2:ℝ)^t ∧ Y.guardedCharge t a ≤ overhead c n := by
  let R := fun (_ n : ℕ) => k*ceilSqrt n
  have hr (_ n : ℕ) (_ : 1 < n) : R 0 n ≤ k*ceilSqrt n := le_rfl
  have hd : Low R := (Low.exp (f := R) (k := k) hr).mono fun _ _ _ => Nat.lt_two_pow_self.le
  have hu := low_dual hd (k := k) hr hh
  have hb := hd.add ((hd.mul (hd.add hu)).add ((Low.const 4).mul ((hd.add (Low.const 1)).pow 2)))
  have hg' := (Low.const 8).mul hg
  have hp := (((hm.add (Low.const 2)).add hg').add hg').add hb
  obtain ⟨a,hc⟩ := evaluate_low hh hp k
  have ho : Low (fun _ n => overhead a n) := ⟨a,fun _ _ _ => le_rfl⟩
  obtain ⟨c,hz⟩ := ho.add (((Low.const 50).add hp).pow 6)
  refine ⟨c,fun p n hn r hR Y t b ht hs hx hY ht' hb' =>
    ⟨Y.guarded_error t b ht hs hx,?_⟩⟩
  have hr' : r ≤ R p n := hR
  have hw : guardPrec t b (massBits Y.A) ≤ guardPrec (m p n) (g p n)
      (R p n + (R p n * (R p n + dualSize (R p n) (h p n)) + A₀ (R p n))) := by
    have hl := bound_le Y.A hY.form
    have hq : bound Y.A ≤ R p n + dualSize (R p n) (h p n) := by
      apply hl.trans
      unfold dualSize
      gcongr
    unfold guardPrec massBits A₀
    gcongr
  have h1 (x) : 0 ≤ (Y.shifted b).G x := by rw [shifted_G]; exact hx x
  have h2 : (Y.shifted b).Source (h p n) :=
    ⟨hY.form,hY.linear,hY.phase,hY.frequency⟩
  apply le_trans _ (hz p n hn)
  exact Nat.add_le_add (hc p n hn hR (Y.shifted b) _ ht hs h1 h2 hw).2
    (Nat.pow_le_pow_left (Nat.add_le_add_left hw _) _)

theorem integer_low {h m g : ℕ → ℕ → ℕ} (hh : Low h) (hm : Low m) (hg : Low g) (k : ℕ) :
    ∃ c, ∀ p n, 1 < n → ∀ {r : ℕ}, r ≤ k * ceilSqrt n → ∀ (Y : PolyInput r) (t : ℕ),
      (Summable fun x : BinaryEC.Duplication.Lattice r => ‖decay (Y.G (embed x))‖) →
      (∀ i j, Y.C i j = Y.C j i) → (∀ z : BinaryEC.Duplication.Lattice r, 0 ≤ Y.G (embed z)) →
      Y.Source (h p n) → t ≤ m p n → Y.guard ≤ g p n →
      ‖toC (Y.guarded t ⌈Y.guard⌉₊) - Y.value‖ ≤ 1/(2:ℝ)^t ∧
      Y.guardedCharge t ⌈Y.guard⌉₊ ≤ overhead c n := by
  obtain ⟨c,hc⟩ := guarded_low hh hm hg k
  refine ⟨c,fun p n hn r hR Y t ha hs hx hY ht' hb' => ?_⟩
  have ht := Y.positive_of_summable ha
  refine hc p n hn hR Y t _ ht hs ?_ hY ht' (Nat.ceil_le.mpr hb')
  intro x
  exact (Y.guard_nonneg ht hx x).trans (add_le_add_right (by exact_mod_cast Nat.le_ceil Y.guard) _)

end ECSolve.Gaussian.Gram.RatForm.PolyInput
