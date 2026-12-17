import ECSolve.PaperFineHeight
import ECSolve.PaperFineReader

namespace ECSolve.FineDigits
open PaperRate PaperRate.LiftedSearch Primary TraceCRT.BinaryPT
def places (n : ℕ) := ceilQuot (ceilSqrt n) (PaperRate.dimension n) * PaperRate.dimension n

theorem dim_bound (n : ℕ) : PaperRate.dimension n ≤ 4 * ceilSqrt n := by
  apply ceilSqrt_le_iff.mpr
  apply (ceilQuot_le _ _).trans
  nlinarith [le_ceilSqrt_sq n]

theorem places_bound {n : ℕ} (_hn : 1 < n) : places n ≤ 5 * ceilSqrt n := by
  have he := Nat.div_mul_le_self (ceilSqrt n + PaperRate.dimension n - 1) (PaperRate.dimension n)
  have := dim_bound n
  unfold places ceilQuot
  omega

theorem radix_bound (p : ℕ) {n : ℕ} (hn : 1 < n) : Admissible.base p n ≤ overhead 7 n := by
  let s := ceilSqrt n
  have hs : 0 < s := small_pos hn
  have hq : ceilQuot n s ≤ s := by
    rw [ceilQuot,Nat.div_le_iff_le_mul_add_pred hs]
    have h : n ≤ s^2 := le_ceilSqrt_sq _
    rw [sq] at h
    omega
  have hp : 2 ≤ 2^s := Nat.one_lt_two_pow (by omega)
  apply (Admissible.base_bounds p n).2.trans
  change 32*(2^ceilQuot n s + 1) ≤ (2^s)^7
  have hq' := Nat.pow_le_pow_right (by decide : 0 < 2) hq
  have hx : 64 ≤ (2^s)^6 := Nat.pow_le_pow_left hp 6
  rw [pow_succ]
  nlinarith

def Low (f : ℕ → ℕ → ℕ) := ∃ k, ∀ p n, 1 < n → f p n ≤ overhead k n
namespace Low
variable {f g : ℕ → ℕ → ℕ}
theorem mono (h : Low f) (he : ∀ p n, 1 < n → g p n ≤ f p n) : Low g := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun p n hn => (he p n hn).trans (hk p n hn)⟩

theorem mul (h : Low f) (i : Low g) : Low (fun p n => f p n * g p n) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := i
  refine ⟨k+l,fun p n hn => ?_⟩
  rw [overhead,pow_add]
  exact Nat.mul_le_mul (hk p n hn) (hl p n hn)

theorem const (c : ℕ) : Low (fun _ _ => c) :=
  ⟨c,fun _ _ hn => Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (Nat.one_lt_two_pow (small_pos hn).ne') c)⟩

theorem add (h : Low f) (i : Low g) : Low (fun p n => f p n + g p n) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := i
  refine ⟨max k l + 1,fun p n hn => ?_⟩
  rw [overhead,pow_succ]
  have ha : 2 ≤ 2^ceilSqrt n := Nat.one_lt_two_pow (small_pos hn).ne'
  apply (Nat.add_le_add (hk p n hn) (hl p n hn)).trans
  apply le_trans _ (Nat.mul_le_mul_left _ ha)
  rw [mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by positivity) (le_max_left _ _))
    (Nat.pow_le_pow_right (by positivity) (le_max_right _ _))

theorem pow (h : Low f) (e : ℕ) : Low (fun p n => f p n ^ e) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k*e,fun p n hn => ?_⟩
  rw [overhead,pow_mul]
  exact Nat.pow_le_pow_left (hk p n hn) e

theorem exp {k : ℕ} (hf : ∀ p n, 1 < n → f p n ≤ k*ceilSqrt n) :
    Low (fun p n => 2^f p n) := by
  refine ⟨k,fun p n hn => ?_⟩
  rw [overhead,← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) (hf p n hn)

theorem width_low : Low (fun _ n => places n) :=
  (exp (f := fun _ n => places n) (fun _ _ hn => places_bound hn)).mono
    (fun _ _ _ => Nat.lt_two_pow_self.le)

theorem dim_low : Low (fun _ n => PaperRate.dimension n) :=
  (exp (f := fun _ n => PaperRate.dimension n) (fun _ n _ => dim_bound n)).mono
    (fun _ _ _ => Nat.lt_two_pow_self.le)

theorem net_of_low {B : ℕ → ℕ → ℕ} (hB : Low B) :
    Low (fun p n => Degree.netBudget (B p n) (places n)) := by
  have hc : Low (fun _ n => Height.cap (4*(3*places n-1)+6)) := by
    apply (exp (f := fun _ n => 4*(4*(3*places n-1)+6+1)) (k := 268) ?_).mono
    · intro p n _
      unfold Height.cap
      rw [pow_mul 2 4]
      exact le_rfl
    intro _ n hn
    have := places_bound hn
    have := small_pos hn
    omega
  have hr : Low (fun _ n => 3^(3*places n-1-1)) := by
    apply (exp (f := fun _ n => 2*(3*places n-1-1)) (k := 30) ?_).mono
    · intro _ n _
      rw [pow_mul 2 2]
      exact Nat.pow_le_pow_left (by decide) _
    intro _ n hn
    have := places_bound hn
    omega
  have hH := (((const 100).mul ((width_low.add (const 1)).pow 3)).mul
    (hB.pow 2)).add (const 1)
  exact (((const 2).mul hc).mul ((const 13).mul hr)).mul ((const 8).mul (hH.pow 2))

theorem net : Low (fun p n => Degree.netBudget (Admissible.base p n) (places n)) :=
  net_of_low (B := Admissible.base) ⟨7,fun p _ hn => radix_bound p hn⟩

end Low

theorem uniform_order : ∃ k, ∀ p n, 1 < n →
    order (Admissible.grouped p n) (PaperRate.dimension n) (Admissible.base p n) (places n)
      ≤ overhead k n * radixY (PaperRate.dimension n) n ^ 2 := by
  obtain ⟨k,hk⟩ := (Low.net.add (Low.const 1)).mul ((Low.const 5).mul Low.dim_low)
  refine ⟨k+5*2,fun p n hn => ?_⟩
  have hy := ((radix_rate tuning).pos n hn).trans_le (Admissible.grouped_bounds p n).1
  apply (order_bound hy _ _ _).trans
  apply (Nat.mul_le_mul (hk p n hn) (Nat.pow_le_pow_left (Admissible.grouped_bounds p n).2 2)).trans
  rw [mul_pow,← mul_assoc,overhead,overhead,overhead,pow_add,pow_mul _ 5]

theorem order_le : ∃ k, ∀ D : CurveInput,
    let n := bitSpan D.q
    order (input D).B (input D).d (radix D) (width D)
      ≤ overhead k n * radixY (PaperRate.dimension n) n ^ 2 := by
  obtain ⟨k,hk⟩ := uniform_order
  exact ⟨k,fun D => hk (selector D.presentation.p) _ (bitSpan_gt_one _)⟩

open Real Filter ECIdentity.Rate

theorem sandwich {f g h : ℕ → ℕ} {c : ℝ}
    (hf : ScaleRate f c) (hh : ScaleRate h c)
    (hle : ∀ n, 1 < n → f n ≤ g n ∧ g n ≤ h n) : ScaleRate g c := by
  have hg (n) (hn : 1 < n) := (hf.pos n hn).trans_le (hle n hn).1
  refine ⟨hg,tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.lim hh.lim ?_ ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast hf.pos n hn) (by exact_mod_cast (hle n hn).1)) (sqrt_nonneg _)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast hg n hn) (by exact_mod_cast (hle n hn).2)) (sqrt_nonneg _)

theorem radix_rate_zero (p : ℕ → ℕ) :
    ScaleRate (fun n => Admissible.base (p n) n) 0 := by
  apply sandwich (SizeRate.fixed 1) (overhead_rate 7)
  intro n hn
  exact ⟨(Nat.succ_pos _).trans_le (Admissible.base_bounds (p n) n).1,radix_bound _ hn⟩

theorem places_rate : ScaleRate places 0 := by
  obtain ⟨k,hk⟩ := Low.width_low
  apply sandwich (SizeRate.fixed 1) (overhead_rate k)
  intro n hn
  exact ⟨(small_pos hn).trans_le (Tuned.covers (tuning.dim_pos hn)),hk 0 _ hn⟩

theorem fine_order_rate (p : ℕ → ℕ) :
    ScaleRate (fun n => order (Admissible.grouped (p n) n) (PaperRate.dimension n)
      (Admissible.base (p n) n) (places n)) (2 * (√12)⁻¹) := by
  obtain ⟨k,hk⟩ := uniform_order
  have hr := (radix_rate tuning).pow 2
  norm_num at hr
  apply sandwich hr (SizeRate.mul_right (overhead_rate k) hr)
  intro n hn
  refine ⟨?_,hk _ _ hn⟩
  unfold order Degree.exponent
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  apply le_trans _ (Nat.le_add_left _ _)
  exact (Nat.pow_le_pow_left (Admissible.grouped_bounds _ _).1 2).trans
    (Nat.le_mul_of_pos_left _ (tuning.dim_pos hn))

end ECSolve.FineDigits
