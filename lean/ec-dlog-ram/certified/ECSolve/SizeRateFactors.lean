import ECSolve.BoundsBits
import ECSolve.SizeRateBudget

/-!
# Normalized logarithms of the reconstruction parameters

The variable n is the bit parameter before substitution. The radix has
normalized logarithm c and the number of digits is negligible compared
with the scale. In particular fixed-base exponentials in the dimension
do not affect the constants below.
-/

namespace ECSolve.SizeRate

open Real Filter ECIdentity.Rate ECSolve.TraceCRT.BinaryPT ECSolve.Expand

variable {F G : ℕ → ℕ} {a b c t : ℝ}

theorem fixed (r : ℕ) (hr : 0 < r := by decide) : ScaleRate (fun _ => r) 0 :=
  ScaleRate.const r hr

theorem retag (h : ScaleRate F a) (he : a = b) : ScaleRate F b := he ▸ h

theorem add_left (h : ScaleRate F a) (j : ScaleRate G b) (hl : b ≤ a) :
    ScaleRate (fun n => F n + G n) a :=
  retag (h.add j) (max_eq_left hl)

theorem add_right (h : ScaleRate F a) (j : ScaleRate G b) (hl : a ≤ b) :
    ScaleRate (fun n => F n + G n) b :=
  retag (h.add j) (max_eq_right hl)

theorem mul_left (h : ScaleRate F a) (j : ScaleRate G 0) :
    ScaleRate (fun n => F n * G n) a :=
  retag (h.mul j) (add_zero _)

theorem mul_right (h : ScaleRate F 0) (j : ScaleRate G b) :
    ScaleRate (fun n => F n * G n) b :=
  retag (h.mul j) (zero_add _)

theorem succ_rate (h : ScaleRate F a) (ha : 0 ≤ a) :
    ScaleRate (fun n => F n + 1) a := add_left h (fixed 1) ha

theorem zero_pow (h : ScaleRate F 0) (r : ℕ) :
    ScaleRate (fun n => F n ^ r) 0 :=
  retag (h.pow r) (mul_zero _)

theorem negligible_rate (h : Tendsto (fun n => (F n : ℝ) / scale n) atTop (nhds 0))
    (hp : ∀ n, 1 < n → 0 < F n) : ScaleRate F 0 := by
  refine ⟨hp, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have he : (1:ℝ) ≤ F n := by exact_mod_cast (hp n hn : 1 ≤ F n)
    exact div_nonneg (logb_nonneg (by norm_num) he) (sqrt_nonneg _)
  · exact Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (log₂_le_self (F n)) (sqrt_nonneg _)

structure Growth (B d : ℕ → ℕ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  base : ScaleRate B c
  positive : ∀ n, 1 < n → 0 < d n
  negligible : Tendsto (fun n => (d n : ℝ) / scale n) atTop (nhds 0)

variable {B d : ℕ → ℕ}

theorem actual : Growth radix dim 1 where
  nonneg := zero_le_one
  base := ⟨fun n _ => by unfold radix; positivity, radix_ratio⟩
  positive _ hn := dim_pos hn
  negligible := dim_tuning.dim_over_scale

theorem tuned (h : Tuning d t) : Growth (fun n => oddBase n (d n)) d t⁻¹ where
  nonneg := (inv_pos.mpr h.positive).le
  base := ⟨fun n _ => by unfold oddBase; positivity, h.oddBase_ratio⟩
  positive _ hn := h.dim_pos hn
  negligible := h.dim_over_scale

namespace Growth

variable (g : Growth B d c)
include g

theorem negligible_of_le (r s : ℕ) (hf : ∀ n, 1 < n → F n ≤ r*d n+s) :
    Tendsto (fun n => (F n : ℝ) / scale n) atTop (nhds 0) := by
  have h := (g.negligible.const_mul (r:ℝ)).add (scale_atTop.const_div_atTop (s:ℝ))
  rw [mul_zero, add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hf n hn) (sqrt_nonneg _)

theorem const_power (a : ℕ) (ha : 0 < a) (r s : ℕ)
    (hf : ∀ n, 1 < n → F n ≤ r*d n+s) : ScaleRate (fun n => a ^ F n) 0 := by
  refine ⟨fun _ _ => Nat.pow_pos ha, ?_⟩
  have h := (g.negligible_of_le r s hf).mul_const (logb 2 (a:ℝ))
  rw [zero_mul] at h
  apply h.congr'
  exact Eventually.of_forall fun _ => by simp only [Nat.cast_pow, logb_pow]; ring

theorem dimension : ScaleRate d 0 := negligible_rate g.negligible g.positive

theorem col : ScaleRate (fun n => 3*d n-1) 0 := by
  apply negligible_rate (g.negligible_of_le 3 0 (fun _ _ => by omega))
  intro n hn
  have := g.positive n hn
  omega

theorem height : ScaleRate (fun n => edgeH (B n) (d n)) (2*c) := by
  refine mul_right (mul_right (fixed 100) (zero_pow (succ_rate g.dimension le_rfl) 3)) ?_
  exact retag (g.base.pow 2) (by norm_num)

theorem external : ScaleRate (fun n => edgeExternal (B n) (d n)) (6*c) := by
  refine retag ((mul_right (mul_right (fixed 20) g.dimension) (g.base.pow 2)).mul
    (g.height.pow 2)) ?_
  push_cast
  ring

theorem tags : ScaleRate (fun n => edgeTags (d n)) 0 :=
  add_left (add_left (fixed 3) (mul_right (fixed 3) g.col) le_rfl)
    (mul_right (fixed 2) (zero_pow g.col 2)) le_rfl

theorem slots : ScaleRate (fun n => edgeSlots (d n)) 0 :=
  add_left (fixed 1) (mul_right (fixed 2) g.tags) le_rfl

theorem short_cap : ScaleRate (fun n => Height.cap (4*(3*d n-1)+6)) 0 :=
  g.const_power 16 (by decide) 12 7 (fun _ _ => by omega)

theorem short_count : ScaleRate (fun n => 13 * 3^(3*d n-1-1)) 0 :=
  mul_right (fixed 13) (g.const_power 3 (by decide) 3 0 (fun _ _ => by omega))

theorem net : ScaleRate (fun n => Degree.netBudget (B n) (d n)) (4*c) := by
  refine mul_right (mul_right (mul_right (fixed 2) g.short_cap) g.short_count)
    (mul_right (fixed 8) ?_)
  exact retag ((succ_rate g.height (by linarith [g.nonneg])).pow 2)
    (by push_cast; ring)

theorem exponent : ScaleRate (fun n => Degree.exponent (B n) (d n)) (2*c) :=
  add_right (mul_right (fixed 4) g.dimension)
    (mul_right g.dimension (retag (g.base.pow 2) (by norm_num))) (by linarith [g.nonneg])

theorem order :
    ScaleRate (fun n => Degree.order (B n) (d n) (Degree.netBudget (B n) (d n))) (6*c) :=
  retag ((succ_rate g.net (by linarith [g.nonneg])).mul g.exponent) (by ring)

theorem precision : ScaleRate (fun n => Bounds.precision (B n) (d n)) (6*c) :=
  mul_right (fixed 2) g.order

end Growth
end ECSolve.SizeRate
