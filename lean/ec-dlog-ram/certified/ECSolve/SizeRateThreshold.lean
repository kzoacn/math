import ECSolve.SizeRateTables

/-!
# Subpower growth and the finite exceptional field sizes

The conclusions for a general upper bound do not require positivity
of the time function.  The sharper two-sided estimates are applied to
the actual number of candidates in the scan.
-/

namespace ECSolve.SizeRate

open Real Filter ECIdentity.Rate ECSolve.TraceCRT.BinaryPT

theorem scale_pos {q : ℕ} (hq : 16 ≤ q) : 0 < lScale q := by
  have hx : 0 < log q := by linarith [logq_ge_two hq]
  have hy : 0 < log (log q) := by linarith [loglog_ge hq, log_two_lower]
  exact sqrt_pos.mpr (mul_pos hx hy)

theorem scale_div_log :
    Tendsto (fun q : ℕ => lScale q / log q) atTop (nhds 0) := by
  have hl : Tendsto (fun q : ℕ => log q) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl).sqrt
  rw [sqrt_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 16] with q hq
  change √(log (log q) / log q) = lScale q / log q
  have hx : 0 < log q := by linarith [logq_ge_two hq]
  have hy : 0 < log (log q) := by linarith [loglog_ge hq, log_two_lower]
  conv_rhs =>
    arg 2
    rw [← Real.sqrt_sq hx.le]
  rw [lScale, ← Real.sqrt_div (mul_pos hx hy).le, sq, mul_div_mul_left _ _ hx.ne']

variable {T : ℕ → ℕ} {c ε : ℝ}

theorem exp_subpower (c : ℝ) (hε : 0 < ε) :
    Tendsto (fun q : ℕ => exp (c*lScale q) / (q:ℝ)^ε) atTop (nhds 0) := by
  have hl : Tendsto (fun q : ℕ => log q) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (scale_div_log.const_mul c).sub_const ε
  rw [mul_zero, zero_sub] at h
  apply (tendsto_exp_atBot.comp (h.neg_mul_atTop (neg_lt_zero.mpr hε) hl)).congr'
  filter_upwards [eventually_ge_atTop 16] with q hq
  have hx : 0 < log q := by linarith [logq_ge_two hq]
  change exp ((c*(lScale q / log q)-ε)*log q) = _
  rw [rpow_def_of_pos (by positivity : (0:ℝ) < q), ← exp_sub, sub_mul, mul_assoc,
    div_mul_cancel₀ _ hx.ne', mul_comm ε]

theorem upper_subpower
    (hT : ∀ δ : ℝ, 0 < δ → ∀ᶠ q in atTop, (T q : ℝ) ≤ exp ((c+δ)*lScale q))
    (hε : 0 < ε) :
    Tendsto (fun q => (T q : ℝ) / (q:ℝ)^ε) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (exp_subpower (c+1) hε) ?_ ?_
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [hT 1 one_pos] with q hq
    exact div_le_div_of_nonneg_right hq (by positivity)

theorem upper_of_ratio
    (hT : Tendsto (fun q => log (T q) / lScale q) atTop (nhds c))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ q in atTop, (T q : ℝ) ≤ exp ((c+δ)*lScale q) := by
  filter_upwards [eventually_ge_atTop 16, hT.eventually_le_const
    (lt_add_of_pos_right c hδ)] with q hq hr
  rcases Nat.eq_zero_or_pos (T q) with he|he
  · rw [he, Nat.cast_zero]
    exact (exp_pos _).le
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr he)).mp ((div_le_iff₀ (scale_pos hq)).mp hr)

theorem subpower
    (hT : Tendsto (fun q => log (T q) / lScale q) atTop (nhds c))
    (hε : 0 < ε) :
    Tendsto (fun q => (T q : ℝ) / (q:ℝ)^ε) atTop (nhds 0) :=
  upper_subpower (upper_of_ratio hT) hε

theorem eventually_lt
    (hT : Tendsto (fun q => log (T q) / lScale q) atTop (nhds c))
    (hε : 0 < ε) :
    ∀ᶠ q in atTop, (T q : ℝ) < (q:ℝ)^ε := by
  filter_upwards [eventually_gt_atTop 0, (subpower hT hε).eventually_lt_const zero_lt_one]
    with q hq ht
  exact (div_lt_one (by positivity : (0:ℝ) < (q:ℝ)^ε)).mp ht

theorem tableSize_pos (q : ℕ) : 0 < Bounds.tableSize q := by
  rw [Bounds.tableSize, oddRadix_eq, columns_eq]
  exact tableSize_rate.pos _ (bits_gt_one q)

theorem tableSize_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, exp ((18 - ε)*lScale q) ≤ (Bounds.tableSize q : ℝ) := by
  filter_upwards [eventually_ge_atTop 16, tableSize_ratio.eventually_const_le
    (sub_lt_self 18 hε)] with q hq hr
  exact (le_log_iff_exp_le (Nat.cast_pos.mpr (tableSize_pos q))).mp
    ((le_div_iff₀ (scale_pos hq)).mp hr)

theorem tableSize_subpower (hε : 0 < ε) :
    Tendsto (fun q => (Bounds.tableSize q : ℝ) / (q:ℝ)^ε) atTop (nhds 0) :=
  subpower tableSize_ratio hε

theorem tableSize_lt : ∀ᶠ q in atTop, Bounds.tableSize q < q := by
  filter_upwards [eventually_lt tableSize_ratio zero_lt_one] with q hq
  rw [Real.rpow_one] at hq
  exact_mod_cast hq

theorem finite_fallback : {q | q < Bounds.tableSize q}.Finite := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp tableSize_lt
  refine (Set.finite_Iio n).subset fun q hq => ?_
  exact lt_of_not_ge fun he => (not_lt.mpr (hn q he).le) hq

/-- Any upper bound for a computation which charges at least one
unit for each candidate must have rate constant at least 18. -/
theorem scan_lower
    (hscan : ∀ᶠ q in atTop, Bounds.tableSize q ≤ T q)
    (hT : ∀ δ : ℝ, 0 < δ → ∀ᶠ q in atTop, (T q : ℝ) ≤ exp ((c+δ)*lScale q)) :
    18 ≤ c := by
  by_contra! hc
  let δ := (18-c)/3
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨q,hq,hs,hl,hu⟩ :=
    ((eventually_ge_atTop 16).and (hscan.and ((tableSize_lower hd).and (hT δ hd)))).exists
  have h := exp_le_exp.mp (hl.trans ((Nat.cast_le.mpr hs).trans hu))
  have := le_of_mul_le_mul_right h (scale_pos hq)
  unfold δ at this
  linarith

end ECSolve.SizeRate
