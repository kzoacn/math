import ECSolve.PaperSearch

/-!
# Counting groups and identifying the dense interpolation cost

The group count uses the two choices at each positive dyadic level in
(7.3). No independence of the affine forms is required for this count.
The final comparison concerns an upper bound used in the older proof.
-/

namespace ECSolve.PaperRate
open Real Filter ECIdentity.Rate SizeRate TraceCRT.BinaryPT Expand

theorem scale_le_dimension {n : ℕ} (hn : 1 < n) :
    scale n ≤ dimension n * (Nat.clog 2 n : ℝ) := by
  have hd : raw n ≤ dimension n := by
    have h : 1 ≤ √(12:ℝ) := by norm_num
    exact (le_mul_of_one_le_left (by unfold raw; positivity) h).trans (tuning.lower n hn)
  apply (sq_le_sq₀ (show 0 ≤ scale n from sqrt_nonneg _) (by positivity)).mp
  rw [scale_sq hn]
  calc
    _ ≤ (n:ℝ) * Nat.clog 2 n := mul_le_mul_of_nonneg_left (log₂_le_clog n) (by positivity)
    _ = (raw n * Nat.clog 2 n)^2 := by rw [mul_pow, ← raw_square hn, mul_assoc, sq (Nat.clog 2 n : ℝ)]
    _ ≤ _ := by have hr := raw_ge_one hn; gcongr

/-- An endpoint width bounded by c times the scale permits this many levels. -/
theorem level_le {n x c : ℕ} (hn : 1 < n) (hx : logb 2 x ≤ c * scale n) :
    Nat.clog 2 x ≤ c * dimension n * Nat.clog 2 n := by
  rw [clog_eq, Nat.ceil_le]
  push_cast
  rw [mul_assoc]
  exact hx.trans (mul_le_mul_of_nonneg_left (scale_le_dimension hn) (by positivity))

/-- A zero level and two endpoints at each positive level. -/
abbrev Groups {m : ℕ} (J : Fin m → ℕ) := (i : Fin m) → Fin (1 + 2 * J i)

theorem group_count {n m r : ℕ} {J : Fin m → ℕ} (hn : 1 < n)
    (hm : m ≤ dimension n)
    (hj : ∀ i, 1 + 2 * J i ≤ (dimension n+1) * Nat.clog 2 n ^ r) :
    Fintype.card (Groups J) ≤ windows r (dimension n) n := by
  have hp := Nat.clog_pos (by decide : 1 < 2) hn
  unfold Groups
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∏ _i : Fin m, ((dimension n+1) * Nat.clog 2 n ^ r) :=
      Finset.prod_le_prod fun i _ => hj i
    _ = ((dimension n+1) * Nat.clog 2 n ^ r)^m := by simp
    _ ≤ ((dimension n+1) * Nat.clog 2 n ^ r)^(dimension n) :=
      Nat.pow_le_pow_right (by positivity) hm
    _ ≤ _ := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm r, pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))

theorem dyadic_count {m : ℕ → ℕ} {c : ℕ} (x : (n : ℕ) → Fin (m n) → ℕ)
    (hm : ∀ᶠ n in atTop, m n ≤ dimension n)
    (hx : ∀ᶠ n in atTop, ∀ i, logb 2 (x n i) ≤ c * scale n) :
    ∀ᶠ n in atTop, Fintype.card (Groups (fun i => Nat.clog 2 (x n i))) ≤
      windows 2 (dimension n) n := by
  filter_upwards [hm, hx, eventually_gt_atTop 1,
    log₂_atTop.eventually (eventually_ge_atTop (2*(c:ℝ)+1))] with n hmn hxn hn hc
  apply group_count hn hmn
  intro i
  have hl : 2*c+1 ≤ Nat.clog 2 n := by exact_mod_cast hc.trans (log₂_le_clog n)
  have hu := level_le hn (hxn i)
  have he := Nat.mul_le_mul_left ((dimension n + 1) * Nat.clog 2 n) hl
  nlinarith [Nat.mul_le_mul_left (2 * c) (Nat.zero_le (Nat.clog 2 n))]

/-- At most 2g low levels with at most B² choices times a local factor.
The entire contribution of the B powers is Y⁴. -/
theorem low_levels {B g p m : ℕ} (hb : 0 < B) (hp : 0 < p) (hm : m ≤ 2*g)
    (sizes : Fin m → ℕ) (hs : ∀ i, sizes i ≤ B^2*p) :
    (∏ i, sizes i) ≤ (B^g)^4 * p^(2*g) := by
  calc
    _ ≤ ∏ _i : Fin m, (B^2*p) := Finset.prod_le_prod fun i _ => hs i
    _ = (B^2*p)^m := by simp
    _ ≤ (B^2*p)^(2*g) := Nat.pow_le_pow_right (by positivity) hm
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, show 2*(2*g) = g*4 by omega]

/-- A cubic term already occurs in the old dense work estimate. -/
theorem dense_cube (B d K A C : ℕ) :
    edgeNodes B d K ^ 3 ≤ prefixWork B d K A C := by
  unfold edgeNodes prefixWork Dense.work
  dsimp only
  let n := nodeCount K (edgeDegree B d K)
  have h : n^3 ≤ n * (75 * (n+1)^2) := by nlinarith [Nat.zero_le (n^3)]
  exact h.trans ((Nat.mul_le_mul_left n (Nat.le_add_left _ _)).trans
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))))

def denseNodes (n : ℕ) :=
  let B := radixY (dimension n) n
  edgeNodes B (dimension n) (TightDegree.precision B (dimension n))

theorem cube_rate : ScaleRate (fun n => denseNodes n ^ 3) (3 * √12) := by
  have g : Growth (fun n => radixY (dimension n) n) dimension (√12)⁻¹ :=
    ⟨by positivity, radix_rate tuning, fun _ => tuning.dim_pos, tuning.dim_over_scale⟩
  refine retag (g.tight_nodes.pow 3) ?_
  norm_num only [Nat.cast_ofNat]
  rw [← div_eq_mul_inv, show (12:ℝ) / √12 = √12 by
    rw [div_eq_iff (by positivity : √(12:ℝ) ≠ 0), ← sq, sq_sqrt (by norm_num)]]

theorem cube_exceeds {time : ℕ → ℕ} (ht : Specification.rate time (√12)) :
    ∀ᶠ q in atTop, time q < denseNodes (bitSpan q)^3 := by
  have h := ht.1.eventually_lt cube_rate.field
    (by nlinarith [show 0 < √(12:ℝ) by positivity])
  filter_upwards [h, eventually_ge_atTop 16] with q hq h16
  have hn := cube_rate.pos _ (bitSpan_gt_one q)
  rcases Nat.eq_zero_or_pos (time q) with he | hp
  · rwa [he]
  have he := (div_lt_div_iff_of_pos_right (SizeRate.scale_pos h16)).mp hq
  exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast hp) (by exact_mod_cast hn)).mp he

theorem dense_budget_exceeds (k r : ℕ) :
    ∀ᶠ q in atTop, ∀ A C : ℕ,
      let n := bitSpan q
      let B := radixY (dimension n) n
      clock k r q < prefixWork B (dimension n) (TightDegree.precision B (dimension n)) A C := by
  filter_upwards [cube_exceeds (rate k r)] with q hq
  exact fun A C => hq.trans_le (dense_cube _ _ _ A C)

end ECSolve.PaperRate
