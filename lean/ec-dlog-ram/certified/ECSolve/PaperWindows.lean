import Smoothing
import ECSolve.PaperPrecision

/-! # Joint dyadic windows for arbitrary integer-valued maps (§7.2)

The maps can be dependent and need not cover the lattice. The comparison
uses a pointwise product bound and one mass bound on the underlying sum.
-/
noncomputable section
namespace ECSolve.Windows
open Real Finset BinaryEC.Smoothing

structure Interval where
  left : ℤ
  len : ℕ
  positive : 0 < len

namespace Interval
variable (w : Interval) (P : ℕ)

def cut (z : ℤ) := sharp (w.left-1) w.len z
def soft (z : ℤ) := smooth (lastWidth P w.len) (w.left-1) w.len z

theorem cut_eq (z : ℤ) :
    w.cut z = if w.left ≤ z ∧ z < w.left + w.len then (1:ℝ) else 0 := by
  unfold cut sharp
  split_ifs <;> first | rfl | omega

theorem cut_bound (z : ℤ) : |w.cut z| ≤ 1 := by
  rw [cut_eq]; split <;> simp

theorem soft_bound (z : ℤ) : |w.soft P z| ≤ 1 := by
  rw [soft, abs_of_nonneg (smooth_nonneg (lastWidth_pos P w.positive) _ _ _), smooth, E]
  exact (sub_le_self _ (Phi_nonneg _)).trans (Phi_le_one _)

theorem soft_error (hp : 0 < P) (z : ℤ) :
    |w.soft P z - w.cut z| ≤ 4 * exp (-4*π*P) := by
  obtain ⟨hs,he⟩ := terminal_l1 hp w.positive (w.left-1)
  exact (hs.le_tsum z (fun _ _ => abs_nonneg _)).trans he

abbrev Choice := Option (Fin (levels P w.len) × Bool)

theorem choice_count : Fintype.card (w.Choice P) = 1 + 2 * levels P w.len := by
  simp [Choice, Nat.mul_comm, Nat.add_comm]

def argument (z : ℤ) : w.Choice P → ℝ
  | none => ((z:ℝ) - mid (w.left-1)) / w.len
  | some (j,b) =>
    ((z:ℝ) - endpoint (mid (w.left-1)) (mid (w.left-1)+w.len) b) / width w.len (j.val+1)

def piece (z : ℤ) (i : w.Choice P) :=
  let x := w.argument P z i
  match i with
  | none => Phi x - Phi (x-1)
  | some (_,b) => sign b * (Phi x - Phi (x/2))

theorem piece_bound (z : ℤ) (i : w.Choice P) : |w.piece P z i| ≤ 1 := by
  have aux (x y : ℝ) : |Phi x - Phi y| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Phi_nonneg x, Phi_le_one y], by linarith [Phi_le_one x, Phi_nonneg y]⟩
  rcases i with _ | ⟨j,b⟩
  · exact aux _ _
  · simp only [piece, abs_mul, show |sign b| = 1 by cases b <;> simp [sign], one_mul]
    exact aux _ _

def stage (z : ℤ) (j : ℕ) := smooth (width w.len j) (w.left-1) w.len z

theorem coarse (z : ℤ) : w.piece P z none = w.stage z 0 := by
  have hl : (w.len:ℝ) ≠ 0 := by exact_mod_cast w.positive.ne'
  simp only [piece, argument, stage, smooth, E, width, pow_zero, div_one]
  congr 2
  field_simp
  ring

theorem fine (z : ℤ) (j : Fin (levels P w.len)) :
    ∑ b, w.piece P z (some (j,b)) = w.stage z (j.val+1) - w.stage z j.val := by
  simp only [Fintype.sum_bool, piece, argument, stage, smooth, E, sign, endpoint,
    ite_true, Bool.false_eq_true, ite_false]
  simp only [← div_mul_eq_div_div, mul_comm _ (2:ℝ), double_width]
  ring

theorem expand (z : ℤ) : w.soft P z = ∑ i, w.piece P z i := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, coarse]
  simp_rw [fine]
  rw [Fin.sum_univ_eq_sum_range (fun j => w.stage z (j+1) - w.stage z j),
    sum_range_sub, add_sub_cancel]
  rfl

end Interval

variable {d : ℕ} (w : Fin d → Interval) (P : ℕ)
abbrev Group := (i : Fin d) → (w i).Choice P

theorem count : Fintype.card (Group w P) = ∏ i, (1 + 2 * levels P (w i).len) := by
  unfold Group
  rw [Fintype.card_pi]
  exact prod_congr rfl fun i _ => (w i).choice_count P

def indicator (x : Fin d → ℤ) := ∏ i, (w i).cut (x i)
def blurred (x : Fin d → ℤ) := ∏ i, (w i).soft P (x i)
def component (b : Group w P) (x : Fin d → ℤ) := ∏ i, (w i).piece P (x i) (b i)

theorem joint (x : Fin d → ℤ) : blurred w P x = ∑ b, component w P b x := by
  simp only [blurred, Interval.expand, component]
  exact Fintype.prod_sum _

private theorem product_error {f g : Fin d → ℝ} {e : ℝ} (hf : ∀ i, |f i| ≤ 1)
    (hg : ∀ i, |g i| ≤ 1) (he : ∀ i, |f i - g i| ≤ e) (s : Finset (Fin d)) :
    |s.prod f - s.prod g| ≤ s.card * e := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    rw [show f i * s.prod f - g i * s.prod g =
      f i * (s.prod f - s.prod g) + (f i - g i) * s.prod g by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_prod, add_mul, one_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hf i)).trans ih)
      ((mul_le_of_le_one_right (abs_nonneg _) (prod_le_one₀ (fun _ _ => abs_nonneg _)
        (fun j _ => hg j))).trans (he i))

theorem joint_error (hp : 0 < P) (x : Fin d → ℤ) :
    |blurred w P x - indicator w x| ≤ d * (4 * exp (-4*π*P)) := by
  simpa only [card_univ, Fintype.card_fin] using!
    product_error (fun i => (w i).soft_bound P (x i)) (fun i => (w i).cut_bound (x i))
      (fun i => (w i).soft_error P hp (x i)) univ

end ECSolve.Windows
