import ECSolve.TraceCRTRate

/-!
# Applying the binary time bound

Analytic estimates for the lengths of loops and tables can be converted
into the numerical hypotheses of the program combinators. This layer also
accepts arbitrary fixed polynomial bounds for the size of the raw input.
-/

namespace ECSolve.TraceCRT.BinaryPT

open Real Filter ECIdentity.Rate

variable {I : Type} {X : I → Tree} {q f : I → ℕ}

/-- Conversion from an analytic inequality to an actual power of the
computable padding length, with the integer exponent rounded upwards. -/
theorem le_scaleBudget_pow {t u : ℕ} {c : ℝ}
    (h : 0 < t → logb 2 t ≤ c * scale (bitSpan u)) :
    t ≤ scaleBudget u ^ ⌈c⌉₊ := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact Nat.zero_le _
  have hp : 0 < scaleBudget u ^ ⌈c⌉₊ := Nat.pow_pos (Nat.pow_pos (by decide))
  apply Nat.cast_le (α := ℝ) |>.mp
  apply (logb_le_logb (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr ht)
    (Nat.cast_pos.mpr hp)).mp
  apply (h ht).trans
  rw [scaleBudget, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, logb_pow, logb_pow,
    log₂_two, mul_one]
  exact mul_le_mul (Nat.le_ceil _) (scale_le_power _) (sqrt_nonneg _) (by positivity)

theorem Small.of_scale_log (X : I → Tree) (q : I → ℕ) {c : ℝ}
    (h : ∀ i, 0 < f i → logb 2 (f i) ≤ c * scale (bitSpan (q i))) :
    Small (BinaryPT.scaled X q) f :=
  ((Small.scaleBudget X q).pow ⌈c⌉₊).mono fun i => le_scaleBudget_pow (h i)

theorem Small.of_rate_budget (X : I → Tree) (q : I → ℕ) (a b c : ℕ)
    (h : ∀ i, f i ≤ budget (bits (q i)) a b c) : Small (BinaryPT.scaled X q) f :=
  Small.of_scale_log X q (c := factor a b c)
    (fun i ht => log₂_rate (bits_gt_one (q i)) ht (h i))

theorem ScaleRate.small {F : ℕ → ℕ} {c : ℝ} (h : ScaleRate F c)
    (X : I → Tree) (q : I → ℕ) :
    Small (scaled X q) (fun i => F (bitSpan (q i))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h.lim.eventually_le_const (lt_add_of_pos_right c zero_lt_one))
  let upper := (Finset.range N).sup F
  apply ((Small.const _ upper).max ((Small.scaleBudget X q).pow ⌈c + 1⌉₊)).mono
  intro i
  rcases lt_or_ge (bitSpan (q i)) N with hlt | hge
  · exact (Finset.le_sup (f := F) (Finset.mem_range.mpr hlt)).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    apply le_scaleBudget_pow
    intro _
    exact (div_le_iff₀ (zero_lt_one.trans_le (scale_ge_one (bitSpan_gt_one _)))).mp (hN _ hge)

theorem ScaleRate.rate_budget (a b c : ℕ) :
    ScaleRate (fun n => budget n a b c) ((b : ℝ) + c) :=
  ⟨fun _ hn => budget_pos hn _ _ _, budget_ratio a b c⟩

theorem ScaleRate.radix : ScaleRate ECIdentity.Rate.radix 1 :=
  ⟨fun _ _ => Nat.succ_pos _, radix_ratio⟩

theorem size_le_bitSpan (u : ℕ) : u.size ≤ bitSpan u := by
  rw [Nat.size_le]
  apply lt_of_le_of_lt (Nat.le_pow_clog (by decide : 1 < 2) u)
  exact Nat.pow_lt_pow_of_lt (by decide : 1 < 2) (by unfold bitSpan; omega)

/-- Convert the generic polynomial size hypothesis relative to the binary
encoding of q to a bound with the bit parameter used in the rate theorem. -/
theorem Small.bitSpan_pow (h : Small (fun i => encode (q i)) f) :
    ∃ p : ℕ, ∀ i, f i ≤ bitSpan (q i) ^ p := by
  obtain ⟨p, hp⟩ := h
  refine ⟨2*p, fun i => (hp i).trans ?_⟩
  rw [pow_mul, width_encode_nat]
  apply Nat.pow_le_pow_left
  have hu := size_le_bitSpan (q i)
  have hthree : 3 ≤ bitSpan (q i) := Nat.le_add_right _ _
  nlinarith

open StackVM

variable {A : I → Type} [∀ i, Pack (A i)] {v : ∀ i, A i}

/-- The time function is a worst-case upper bound depending on q alone.
The limit concerns that upper bound, including all preprocessing. -/
theorem P.subexponential (hv : P (BinaryPT.scaled X q) v) (hq : P X q)
    (hw : Small (fun i => encode (q i)) (fun i => (X i).width)) :
    ∃ m : Machine, ∃ c : ℕ, ∃ time : ℕ → ℕ,
      (∀ i, m.step^[time (q i)] (some m.start, io (X i).bits []) =
        (none, io (encode (v i)).bits [])) ∧
      Tendsto (fun u => log (time u) / lScale u) atTop (nhds (c : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop,
        (time u : ℝ) ≤ exp ((c + ε) * lScale u)) := by
  obtain ⟨p, hp⟩ := hw.bitSpan_pow
  obtain ⟨m, a, k, hm, hcost⟩ := hv.scaled_steps hq hp
  refine ⟨m, max 1 k, fun u => scaledTime p a k (BinaryPT.bitSpan u), hm, ?_, ?_⟩
  · simpa only [Nat.cast_max, Nat.cast_one] using scaledTime_ratio p a k
  · simpa only [Nat.cast_max, Nat.cast_one] using hcost

#print axioms Small.of_rate_budget
#print axioms ScaleRate.small
#print axioms P.subexponential

end ECSolve.TraceCRT.BinaryPT
