/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/LLLTerminal.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.ReductionSpec

/-!
# First-column guarantee at the end of an LLL pass

Each successful adjacent test bounds the first squared length by twice the
next projected squared length. Projection drops a nonnegative square from
the norm of any input vector. The argument follows the actual recursive pass.
-/

namespace DLog.RationalLLL

open Matrix
open DLog.Triangular (Mat Positive Z point triangularize)
open DLog.RationalGeometry (QMat castMatrix)
open DLog.GramMatrix (Valid change)
open DLog.GramShortest (normSq first normSq_first normSq_cast)
open DLog.FastMatrix (tabulate_eq)

variable {n : ℕ}

/-- The first column of any pass is the first coordinate vector. -/
theorem sweep_col_zero (δ : ℚ) (G : QMat (n + 1)) (i : Fin n) :
    readTable (sweep δ G).cols i.succ 0 = 0 :=
  (sweep_upper δ G).1 (Fin.succ_pos i)

theorem sweep_first_param (δ : ℚ) (G : QMat n) :
    normSq (change G (readTable (sweep δ G).cols)) (first n) = normSq G (first n) := by
  cases n with
  | zero => simp [normSq, dotProduct]
  | succ n =>
    rw [normSq_first, normSq_first]
    have h := (sweep_upper δ G).2 0
    simp only [change, tabulate_eq, Matrix.mul_apply, transpose_apply, Matrix.map_apply,
      Fin.sum_univ_succ, h, sweep_col_zero, map_zero, map_one,
      mul_zero, zero_mul, one_mul, mul_one, Finset.sum_const_zero, add_zero]

theorem sweep_first (G : QMat n) :
    normSq (change G (readTable (sweep (3/4) G).cols)) (first n) = normSq G (first n) :=
  sweep_first_param _ _

/-- Only the first coefficient contributes to the correction of the second
column, because the recursive pass fixes its own first column. -/
theorem correction_zero (δ : ℚ) (G : QMat (n + 1)) (u : Vector ℚ (n + 1)) :
    (corrections u (readTable (sweep δ G).cols)).get 0 = -round (u.get 0) := by
  rw [corrections_apply, Fin.sum_univ_succ]
  simp only [(sweep_upper δ G).2 0, sweep_col_zero, Int.cast_zero, Int.cast_one,
    mul_one, mul_zero, Finset.sum_const_zero, add_zero]

/-- A successful pass in rank at least two tests the size-reduced second
column and certifies the whole projected suffix. -/
theorem sweep_none_succ {G : QMat (n + 2)} {δ : ℚ} (h : (sweep δ G).violation = none) :
    let z := (-round (G 0 1 / G 0 0) : ℤ)
    δ * G 0 0 ≤ G 1 1 + (z : ℚ) * (2 * G 0 1 + z * G 0 0) ∧
      (sweep δ (project G (coefficients G))).violation = none := by
  rw [sweep] at h
  dsimp only at h
  rw [tabulate_eq] at h
  simp only [firstViolation, correction_zero, coefficients, DLog.FastMatrix.get_ofFn,
    Fin.succ_zero_eq_one] at h
  split at h
  · contradiction
  · rename_i htest
    exact ⟨le_of_not_gt htest, Option.map_eq_none_iff.mp h⟩

private theorem positive_factor {G : QMat n} (hg : Valid G) :
    ∃ R : Mat n, Positive R ∧ castMatrix G = Rᵀ * R := by
  obtain ⟨F, hf, hF⟩ := hg
  obtain ⟨U, hu, hr⟩ := triangularize hf
  exact ⟨U * F, hr, by rw [hF, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
    hu, Matrix.one_mul]⟩

/-- Projection keeps the tail coordinates and removes just one square. -/
theorem projection_le {G : QMat (n + 1)} (hg : Valid G) (z : Z (n + 1)) :
    Valid (project G (coefficients G)) ∧
      normSq (project G (coefficients G)) (z ∘ Fin.succ) ≤ normSq G z := by
  obtain ⟨R, hr, hR⟩ := positive_factor hg
  have hp := projected_gram hr hR
  refine ⟨⟨DLog.HKZ.tailBlock R, (DLog.HKZ.tailBlock_positive hr).det_pos.ne', hp⟩, ?_⟩
  have he (i : Fin n) : point R z i.succ =
      point (R.submatrix Fin.succ Fin.succ) (z ∘ Fin.succ) i := by
    simp only [point, mulVec, dotProduct]
    have hx : R i.succ 0 = 0 := hr.upper (Fin.succ_pos i)
    rw [Fin.sum_univ_succ, hx, zero_mul, zero_add]
    rfl
  rw [← Rat.cast_le (K := ℝ), normSq_cast hp, normSq_cast hR,
    SplitGeometry.squared, SplitGeometry.squared, dotProduct, dotProduct]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [he]
  exact le_add_of_nonneg_left (mul_self_nonneg _)

/-- The residual coefficient is at most one half in absolute value. -/
private theorem reduced_pair {a b d : ℚ} (ha : 0 < a)
    (h : let t := (-round (b / a) : ℤ)
         3 / 4 * a ≤ d + (t : ℚ) * (2 * b + t * a)) :
    a ≤ 2 * (d - b * (b / a)) := by
  let t := (-round (b / a) : ℤ)
  have ht : |b / a + (t : ℚ)| ≤ 1 / 2 := by
    simpa only [t, Int.cast_neg, sub_eq_add_neg] using abs_sub_round (b / a)
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hs
  have he : d + (t : ℚ) * (2 * b + t * a) = d - b * (b / a) + a * (b / a + t)^2 := by
    field_simp
    ring
  change 3 / 4 * a ≤ d + (t : ℚ) * (2 * b + t * a) at h
  rw [he] at h
  linarith only [h, mul_le_mul_of_nonneg_left hs ha.le]

theorem terminal_pair {G : QMat (n + 2)} (hg : Valid G)
    (h : (sweep (3/4) G).violation = none) :
    G 0 0 ≤ 2 * project G (coefficients G) 0 0 ∧
      (sweep (3/4) (project G (coefficients G))).violation = none := by
  obtain ⟨hp, ht⟩ := sweep_none_succ h
  have ha := GramShortest.normSq_pos hg (GramShortest.first_ne_zero (Nat.succ_pos _))
  rw [normSq_first] at ha
  have hs : G 1 0 = G 0 1 := by
    obtain ⟨F, _, hF⟩ := hg
    have hx : (castMatrix G)ᵀ = castMatrix G := by rw [hF, transpose_mul, transpose_transpose]
    have hy : (G 1 0 : ℝ) = G 0 1 := congrArg (fun M : Mat (n + 2) => M 0 1) hx
    exact_mod_cast hy
  refine ⟨?_, ht⟩
  simp only [project, Matrix.of_apply, coefficients, DLog.FastMatrix.get_ofFn, Fin.succ_zero_eq_one, hs]
  exact reduced_pair ha hp

/-- When all suffix coordinates vanish, the vector is a nonzero integer
multiple of the first coordinate vector. -/
theorem head_le_of_zero_tail {G : QMat (n + 1)} (hg : Valid G)
    {z : Z (n + 1)} (hz : z ≠ 0) (ht : z ∘ Fin.succ = 0) :
    normSq G (first (n + 1)) ≤ normSq G z := by
  have he : z = fun i => z 0 * first (n + 1) i := by
    funext i
    cases i using Fin.cases with
    | zero => simp [first]
    | succ i =>
      have hi : z i.succ = 0 := congrFun ht i
      simp [hi, first]
  have hn : z 0 ≠ 0 := by
    intro h0
    apply hz
    rw [he]
    funext i
    simp [h0]
  have ha : (1 : ℚ) ≤ |(z 0 : ℚ)| := by exact_mod_cast Int.one_le_abs hn
  have hs : (1 : ℚ) ≤ (z 0 : ℚ)^2 := by
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one ha 2
  rw [he, GramShortest.normSq_scale]
  exact le_mul_of_one_le_left
    (GramShortest.normSq_pos hg (GramShortest.first_ne_zero (Nat.succ_pos _))).le hs

/-- A terminal pass certifies the usual rank-dependent factor `2^(n-1)`
for squared lengths. Each descent costs one factor of two. -/
theorem terminal_first_le {G : QMat n} (hg : Valid G)
    (h : (sweep (3/4) G).violation = none) (z : Z n) (hz : z ≠ 0) :
    normSq G (first n) ≤ (2 : ℚ) ^ (n - 1) * normSq G z := by
  induction n with
  | zero => exact (hz (Subsingleton.elim _ _)).elim
  | succ n ih =>
    by_cases ht : z ∘ Fin.succ = 0
    · exact (head_le_of_zero_tail hg hz ht).trans
        (le_mul_of_one_le_left (GramShortest.normSq_pos hg hz).le (one_le_pow₀ (by norm_num)))
    cases n with
    | zero => exact (ht (Subsingleton.elim _ _)).elim
    | succ n =>
      obtain ⟨hv, htail⟩ := terminal_pair hg h
      obtain ⟨hproj, hnorm⟩ := projection_le hg z
      have hrec := ih hproj htail _ ht
      rw [normSq_first] at hrec ⊢
      calc
        _ ≤ 2 * project G (coefficients G) 0 0 := hv
        _ ≤ 2 * ((2 : ℚ) ^ n * normSq G z) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact hrec.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
        _ = _ := by rw [Nat.succ_sub_one, pow_succ', mul_assoc]

theorem terminal_bound {G : QMat n} (hg : Valid G)
    (h : (sweep (3/4) G).violation = none) (z : Z n) (hz : z ≠ 0) :
    normSq (change G (readTable (sweep (3/4) G).cols)) (first n) ≤
      (2 : ℚ)^n * normSq G z := by
  rw [sweep_first]
  exact (terminal_first_le hg h z hz).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (GramShortest.normSq_pos hg hz).le)

end DLog.RationalLLL
