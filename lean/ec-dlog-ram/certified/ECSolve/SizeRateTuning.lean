import ECSolve.SizeRateDim

/-!
# Dimension powers at a tuned radix

The logarithm of the dimension is asymptotic to half the logarithm
of the bit parameter.  The ceiling and the extra coordinate in the
phase budget are included in the limits.
-/

namespace ECSolve.SizeRate
open Real Filter ECIdentity.Rate ECSolve.TraceCRT.BinaryPT

theorem clog_log_ratio :
    Tendsto (fun n : ℕ => logb 2 (Nat.clog 2 n) / logb 2 n) atTop (nhds 0) := by
  have hm : Tendsto (fun n : ℕ => (Nat.clog 2 n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => log₂_le_clog n) log₂_atTop
  have h := ((Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp hm).mul
    clog_ratio
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hc := Nat.clog_pos (by decide : 1 < 2) hn
  simp only [Function.comp_apply, id_eq]
  rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]

variable {d : ℕ → ℕ} {t : ℝ}

theorem log_dim_bounds (h : Tuning d t) {n : ℕ} (hn : 1 < n) :
    logb 2 n + logb 2 (t^2) - logb 2 (Nat.clog 2 n) ≤ 2*logb 2 ((d n:ℝ)+1) ∧
      2*logb 2 ((d n:ℝ)+1) ≤ logb 2 n + logb 2 ((t+3)^2) := by
  have hcl := Nat.clog_pos (by decide : 1 < 2) hn
  have ht := h.positive
  have hr := raw_ge_one hn
  have hr₀ : 0 < raw n := zero_lt_one.trans_le hr
  have hl : (n:ℝ)*t^2 ≤ ((d n:ℝ)+1)^2 * Nat.clog 2 n := by
    calc
      _ = (t*raw n)^2 * Nat.clog 2 n := by rw [← raw_square hn]; ring
      _ ≤ _ := by
        have he := h.lower n hn
        gcongr
        linarith
  have hu : ((d n:ℝ)+1)^2 ≤ (n:ℝ)*(t+3)^2 := by
    have he : (d n:ℝ)+1 ≤ (t+3)*raw n := by linarith [h.upper n hn]
    have hs : raw n ^ 2 ≤ (n:ℝ) := by
      rw [← raw_square hn]
      exact le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast (hcl : 1 ≤ Nat.clog 2 n))
    calc
      _ ≤ ((t+3)*raw n)^2 := by gcongr
      _ = raw n ^ 2 * (t+3)^2 := by ring
      _ ≤ _ := by gcongr
  have h₁ := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hl
  have h₂ := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hu
  rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
    logb_pow, logb_pow, Nat.cast_ofNat] at h₁
  rw [logb_pow, Nat.cast_ofNat, logb_mul (by positivity) (by positivity)] at h₂
  refine ⟨?_,h₂⟩
  rw [logb_pow, Nat.cast_ofNat]
  linarith

theorem log_dim_ratio (h : Tuning d t) :
    Tendsto (fun n : ℕ => logb 2 ((d n:ℝ)+1) / logb 2 n)
      atTop (nhds ((1:ℝ)/2)) := by
  have hl := (((log₂_atTop.const_div_atTop (logb 2 (t^2))).const_add 1).sub
    clog_log_ratio).div_const 2
  have hu := ((log₂_atTop.const_div_atTop (logb 2 ((t+3)^2))).const_add 1).div_const 2
  rw [add_zero, sub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have h₀ := zero_lt_one.trans_le (log₂_ge_one hn)
    calc
      _ = (logb 2 n + logb 2 (t^2) - logb 2 (Nat.clog 2 n)) / logb 2 n / 2 := by
        congr 1
        rw [sub_div, add_div, div_self h₀.ne']
      _ ≤ (2 * logb 2 ((d n:ℝ)+1)) / logb 2 n / 2 :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right (log_dim_bounds h hn).1 h₀.le) (by norm_num)
      _ = _ := by ring
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have h₀ := zero_lt_one.trans_le (log₂_ge_one hn)
    calc
      _ = (2 * logb 2 ((d n:ℝ)+1)) / logb 2 n / 2 := by ring
      _ ≤ (logb 2 n + logb 2 ((t+3)^2)) / logb 2 n / 2 :=
        div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right (log_dim_bounds h hn).2 h₀.le) (by norm_num)
      _ = _ := by rw [add_div, div_self h₀.ne']

theorem dimPower_rate (h : Tuning d t) :
    ScaleRate (fun n => (d n+1)^(d n+1)) (t/2) := by
  refine ⟨fun _ _ => Nat.pow_pos (Nat.succ_pos _), ?_⟩
  have hv := (h.dim_ratio.add log₂_over_scale).mul (log_dim_ratio h)
  rw [add_zero, mul_one_div] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have h₀ := zero_lt_one.trans_le (log₂_ge_one hn)
  have h₁ := zero_lt_one.trans_le (scale_ge_one hn)
  simp only [Nat.cast_pow, logb_pow, Nat.cast_add, Nat.cast_one]
  field_simp

theorem dimPower_ratio (h : Tuning d t) :
    Tendsto (fun q => log (((d (bits q)+1)^(d (bits q)+1) : ℕ):ℝ) / lScale q)
      atTop (nhds (t/2)) :=
  (dimPower_rate h).field

end ECSolve.SizeRate
