/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/LLLPotential.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.RationalLLL

/-!
# Scaling and integrality of the exact LLL potential

The two nested least-common-multiple folds clear all Gram entries. The
recursive pivot product equals the product of the nonempty leading Gram
determinants. For integral inputs each of those is a positive integer.
-/

namespace DLog.RationalLLL

open Matrix Finset
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Triangular (Mat Positive triangularize front)
open DLog.GramData (leading)
open DLog.GramMatrix (Valid)
open DLog.FastMatrix (tabulate_eq)

variable {n k : ℕ}

private theorem fold_cover {α β : Type*} (step : ℕ → α → ℕ) (D : α → β → ℕ)
    (hs : ∀ d, 0 < d → ∀ i, 0 < step d i ∧ d ∣ step d i ∧ ∀ j, D i j ∣ step d i)
    (xs : List α) (d : ℕ) (hd : 0 < d) :
    0 < xs.foldl step d ∧ d ∣ xs.foldl step d ∧ ∀ i ∈ xs, ∀ j, D i j ∣ xs.foldl step d := by
  induction xs generalizing d with
  | nil => exact ⟨hd, dvd_refl _, fun _ hi => (List.not_mem_nil hi).elim⟩
  | cons x xs ih =>
    obtain ⟨hp, hdiv, hrow⟩ := hs d hd x
    obtain ⟨hp', hdiv', htail⟩ := ih _ hp
    rw [List.foldl_cons]
    refine ⟨hp', hdiv.trans hdiv', fun i hi j => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact (hrow j).trans hdiv'
    · exact htail i hi j

private theorem denominator_spec (G : QMat n) :
    0 < denominator G ∧ ∀ i j, (G i j).den ∣ denominator G := by
  let row := fun d i => (List.finRange n).foldl (fun e j => Nat.lcm e (G i j).den) d
  have hr (d : ℕ) (hd : 0 < d) (i : Fin n) :
      0 < row d i ∧ d ∣ row d i ∧ ∀ j, (G i j).den ∣ row d i := by
    have h := fold_cover (fun e j => Nat.lcm e (G i j).den) (fun j (_ : Unit) => (G i j).den)
      (fun e he j => ⟨Nat.lcm_pos he (Rat.den_pos _), Nat.dvd_lcm_left _ _,
        fun _ => Nat.dvd_lcm_right _ _⟩) (List.finRange n) d hd
    exact ⟨h.1, h.2.1, fun j => h.2.2 j (List.mem_finRange _) ()⟩
  have h := fold_cover row (fun i j => (G i j).den) hr (List.finRange n) 1 one_pos
  exact ⟨h.1, fun i => h.2.2 i (List.mem_finRange _)⟩

theorem denominator_pos (G : QMat n) : 0 < denominator G :=
  (denominator_spec G).1

theorem denominator_integral (G : QMat n) (i j : Fin n) :
    ∃ a : ℤ, ((denominator G : ℚ) • G) i j = (a : ℚ) := by
  obtain ⟨d, he⟩ := (denominator_spec G).2 i j
  refine ⟨(G i j).num * d, ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, he, Nat.cast_mul, mul_right_comm,
    Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]

private theorem triangular_gram {G : QMat n} (hg : Valid G) :
    ∃ R : Mat n, Positive R ∧ castMatrix G = Rᵀ * R := by
  obtain ⟨F, hf, h⟩ := hg
  obtain ⟨U, hu, hp⟩ := triangularize hf
  refine ⟨_, hp, ?_⟩
  rw [h, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul]

private theorem project_valid_aux {G : QMat (n + 1)} (hg : Valid G) :
    Valid (project G (coefficients G)) := by
  obtain ⟨R, hr, h⟩ := triangular_gram hg
  have ht : Positive (R.submatrix Fin.succ Fin.succ) :=
    ⟨fun {_ _} he => hr.upper (Fin.succ_lt_succ_iff.mpr he), fun i => hr.diag i.succ⟩
  exact ⟨_, ht.det_pos.ne', projected_gram hr h⟩

private theorem project_scale (G : QMat (n + 1)) {d : ℚ} (hd : 0 < d) :
    project (d • G) (coefficients (d • G)) = d • project G (coefficients G) := by
  ext i j
  simp only [project, coefficients, DLog.FastMatrix.get_ofFn, of_apply, Matrix.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ hd.ne', mul_sub, mul_assoc]

theorem potential_scale {G : QMat n} (hg : Valid G) {d : ℚ} (hd : 0 < d) :
    potential (d • G) = d ^ (n * (n + 1) / 2) * potential G := by
  induction n with
  | zero => simp [potential]
  | succ n ih =>
    have he : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring,
        Nat.add_mul_div_left _ _ (by decide)]
    rw [potential, potential, tabulate_eq, tabulate_eq, project_scale G hd,
      ih (project_valid_aux hg), Matrix.smul_apply, smul_eq_mul, mul_pow, he, pow_add d (n * (n + 1) / 2) (n + 1)]
    ring

theorem leading_det_pos {G : QMat n} (hg : Valid G) {k : ℕ} (hk : k ≤ n) :
    0 < (leading G k).det := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨R, hr, h⟩ := triangular_gram hg
  apply (Rat.cast_pos (K := ℝ)).mp
  rw [RationalGeometry.cast_det, GramData.leading_eq G hr h, det_mul, det_transpose]
  exact mul_pos hr.front_pos.det_pos hr.front_pos.det_pos

private theorem leading_valid_aux {G : QMat n} (hg : Valid G) (hk : k ≤ n) :
    Valid (leading G k) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨R, hr, h⟩ := triangular_gram hg
  exact ⟨front k l R, hr.front_pos.det_pos.ne', GramData.leading_eq G hr h⟩

/-- Removing the first pivot gives the exact Schur determinant factor. -/
theorem det_eq_pivot_mul {G : QMat (n + 1)} (hg : Valid G) :
    G.det = G 0 0 * (project G (coefficients G)).det := by
  obtain ⟨R, hr, h⟩ := triangular_gram hg
  have ht : Positive (R.submatrix Fin.succ Fin.succ) :=
    ⟨fun {_ _} he => hr.upper (Fin.succ_lt_succ_iff.mpr he), fun i => hr.diag i.succ⟩
  have he : R.det = R 0 0 * (R.submatrix Fin.succ Fin.succ).det := by
    rw [det_of_upperTriangular hr.upper, det_of_upperTriangular ht.upper,
      Fin.prod_univ_succ]
    rfl
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_mul, RationalGeometry.cast_det, RationalGeometry.cast_det, h,
    projected_gram hr h, gram_first hr h, det_mul, det_transpose, det_mul, det_transpose, he]
  ring

private theorem project_leading_eq (G : QMat (n + 1)) (hk : k ≤ n) :
    project (leading G (k + 1)) (coefficients (leading G (k + 1))) =
      leading (project G (coefficients G)) k := by
  simp only [leading, dif_pos hk, dif_pos (Nat.succ_le_succ hk)]
  ext i j
  simp only [project, coefficients, DLog.FastMatrix.get_ofFn, of_apply, submatrix_apply]
  rfl

theorem leading_det_succ {G : QMat (n + 1)} (hg : Valid G) (hk : k ≤ n) :
    (leading G (k + 1)).det = G 0 0 * (leading (project G (coefficients G)) k).det := by
  have h₀ : leading G (k + 1) 0 0 = G 0 0 := by
    rw [leading, dif_pos (Nat.succ_le_succ hk)]
    rfl
  rw [det_eq_pivot_mul (leading_valid_aux hg (Nat.succ_le_succ hk)), h₀, project_leading_eq G hk]

/-- The rational algorithm computes exactly the classical LLL potential. -/
theorem potential_eq_prod_leading {G : QMat n} (hg : Valid G) :
    potential G = ∏ i ∈ range n, (leading G (i + 1)).det := by
  induction n with
  | zero => simp [potential]
  | succ n ih =>
    rw [potential, tabulate_eq, ih (project_valid_aux hg)]
    calc
      _ = ∏ i ∈ range (n + 1), G 0 0 * (leading (project G (coefficients G)) i).det := by
        rw [prod_mul_distrib, prod_const, card_range, prod_range_succ', det_isEmpty, mul_one]
      _ = _ := prod_congr rfl fun i hi => (leading_det_succ hg (Nat.lt_succ_iff.mp
        (mem_range.mp hi))).symm

theorem potential_pos {G : QMat n} (hg : Valid G) : 0 < potential G := by
  rw [potential_eq_prod_leading hg]
  exact prod_pos fun _ hi => leading_det_pos hg (mem_range.mp hi)

/-- Integrality of the entries suffices for integrality of every prefix
determinant, even though elimination may introduce rational pivots. -/
theorem leading_det_integral {G : QMat n} (hint : ∀ i j, ∃ a : ℤ, G i j = (a : ℚ)) (k : ℕ) :
    ∃ a : ℤ, (leading G k).det = (a : ℚ) := by
  have h : ∀ i j, ∃ a : ℤ, leading G k i j = (a : ℚ) := by
    intro i j
    rw [leading]
    split
    · exact hint _ _
    · exact ⟨0, by simp⟩
  choose f hf using h
  let M : Realization.ZMat k := Matrix.of f
  have he : leading G k = M.map (fun a => (a : ℚ)) := by
    ext i j
    exact hf i j
  exact ⟨M.det, by rw [he, Int.cast_det]⟩

theorem potential_integral {G : QMat n} (hg : Valid G)
    (hint : ∀ i j, ∃ a : ℤ, G i j = (a : ℚ)) :
    ∃ a : ℤ, potential G = (a : ℚ) := by
  choose a ha using leading_det_integral hint
  refine ⟨∏ i ∈ range n, a (i + 1), ?_⟩
  rw [potential_eq_prod_leading hg, Int.cast_prod]
  exact prod_congr rfl fun i _ => ha (i + 1)

/-- The potential of an integral full-rank Gram matrix is at least one. -/
theorem potential_ge_one {G : QMat n} (hg : Valid G)
    (hint : ∀ i j, ∃ a : ℤ, G i j = (a : ℚ)) : 1 ≤ potential G := by
  obtain ⟨a, ha⟩ := potential_integral hg hint
  have h := potential_pos hg
  rw [ha, Int.cast_pos] at h
  rw [ha]
  exact_mod_cast (show (1 : ℤ) ≤ a by omega)

end DLog.RationalLLL
