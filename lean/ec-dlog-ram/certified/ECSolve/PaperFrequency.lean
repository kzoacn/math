import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite Fourier reduction for the damped tables in §6.3 -/
noncomputable section
namespace ECSolve.Damping
open Finset Real

structure Axis where
  width : ℕ
  positive : 0 < width
  weight : ℕ → ℂ

namespace Axis
variable (a : Axis) (h : ℕ) (τ : ℝ)

def period := 8 * max h 1 * a.width

instance : NeZero (a.period h) :=
  ⟨(Nat.mul_pos (Nat.mul_pos (by decide : 0 < 8) (by omega : 0 < max h 1)) a.positive).ne'⟩

theorem width_le : a.width ≤ a.period h := by
  unfold period
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (by omega))

def ratio (x : ℕ) := (x : ℝ) / a.width

theorem ratio_nonneg (x : ℕ) : 0 ≤ a.ratio x := by unfold ratio; positivity

theorem ratio_lt {x : ℕ} (hx : x < a.width) : a.ratio x < 1 :=
  (div_lt_one (by exact_mod_cast a.positive : 0 < (a.width:ℝ))).mpr (by exact_mod_cast hx)

def target (x : ℕ) := if x < a.width then a.weight x else 0

def table (j : ZMod (a.period h)) : ℂ :=
  a.target j.val * Real.exp (τ * a.ratio j.val)

def damped (x : ℕ) : ℂ :=
  (Real.exp (-τ * a.ratio x) : ℂ) * a.table h τ x

theorem exact_inside {x : ℕ} (hx : x < a.width) : a.damped h τ x = a.target x := by
  rw [damped, table, ZMod.val_natCast, Nat.mod_eq_of_lt (hx.trans_le (a.width_le h)),
    mul_left_comm, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel,
    Real.exp_zero, Complex.ofReal_one, mul_one]

theorem tail {x : ℕ} (hx : a.width ≤ x) (hne : a.damped h τ x ≠ 0) :
    8 * (h:ℝ) ≤ a.ratio x := by
  have hp : a.period h ≤ x := by
    by_contra! hl
    apply hne
    simp [damped, table, ZMod.val_natCast, Nat.mod_eq_of_lt hl, target, hx.not_gt]
  apply (le_div_iff₀ (by exact_mod_cast a.positive : 0 < (a.width:ℝ))).mpr
  exact_mod_cast (show 8*h*a.width ≤ x from le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left h 1))) hp)

def coeff (b : ZMod (a.period h)) : ℂ :=
  (a.period h : ℂ)⁻¹ * ZMod.dft (a.table h τ) b

def wave (b : ZMod (a.period h)) (x : ℕ) : ℂ :=
  (ZMod.stdAddChar (b * (x : ZMod (a.period h))) : ℂ)

theorem wave_norm (b : ZMod (a.period h)) (x : ℕ) : ‖a.wave h b x‖ = 1 :=
  Circle.norm_coe _

theorem inversion (x : ℕ) :
    a.table h τ x = ∑ b, a.coeff h τ b * a.wave h b x := by
  have he := congrFun (ZMod.dft.symm_apply_apply (a.table h τ)) (x : ZMod (a.period h))
  rw [ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum] at he
  rw [← he]
  apply sum_congr rfl
  intro b _
  rw [smul_eq_mul, coeff, wave]
  ring

theorem table_norm {A : ℝ} (ha : 0 ≤ A) (ht : 0 ≤ τ)
    (hw : ∀ j < a.width, ‖a.weight j‖ ≤ A) (j : ZMod (a.period h)) :
    ‖a.table h τ j‖ ≤ A * Real.exp τ := by
  rw [table, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  unfold target
  split
  · next hj =>
      exact mul_le_mul (hw _ hj) (Real.exp_le_exp.mpr (mul_le_of_le_one_right ht
        (a.ratio_lt hj).le)) (Real.exp_pos _).le ha
  · simp only [norm_zero, zero_mul]; positivity

end Axis

variable {h : ℕ} (a : Fin h → Axis) (τ : ℝ)
abbrev Frequency := (i : Fin h) → ZMod ((a i).period h)

def value (x : Fin h → ℕ) := ∏ i, (a i).target (x i)
def approx (x : Fin h → ℕ) := ∏ i, (a i).damped h τ (x i)
def energy (x : Fin h → ℕ) := ∑ i, (a i).ratio (x i)
def weight (b : Frequency a) := ∏ i, (a i).coeff h τ (b i)
def phase (b : Frequency a) (x : Fin h → ℕ) := ∏ i, (a i).wave h (b i) (x i)

theorem frequency_count : Fintype.card (Frequency a) = ∏ i, (a i).period h := by
  simp [Frequency, Fintype.card_pi, ZMod.card]

theorem phase_norm (b : Frequency a) (x : Fin h → ℕ) : ‖phase a b x‖ = 1 := by
  simp [phase, norm_prod, Axis.wave_norm]

theorem energy_nonneg (x : Fin h → ℕ) : 0 ≤ energy a x :=
  sum_nonneg fun i _ => (a i).ratio_nonneg _

theorem factorization (x : Fin h → ℕ) :
    approx a τ x = (Real.exp (-τ * energy a x) : ℂ) *
      ∏ i, (a i).table h τ (x i) := by
  simp only [approx, Axis.damped, prod_mul_distrib, energy, Finset.mul_sum, Real.exp_sum,
    Complex.ofReal_prod]

theorem expansion (x : Fin h → ℕ) :
    approx a τ x = ∑ b : Frequency a, weight a τ b *
      ((Real.exp (-τ * energy a x) : ℂ) * phase a b x) := by
  rw [factorization]
  simp_rw [Axis.inversion]
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  rw [prod_mul_distrib, weight, phase, mul_left_comm]

end ECSolve.Damping
