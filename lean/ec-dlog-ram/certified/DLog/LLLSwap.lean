/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/LLLSwap.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.RationalLLL
import DLog.GramShortest
import DLog.LLLPotential

/-!
# Descent for an adjacent exchange in rational LLL

The recursive proof distinguishes an exchange involving the first column
from an exchange confined to the projected suffix.
-/

namespace DLog.RationalLLL

open Matrix
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Realization (ZMat)
open DLog.FastMatrix (tabulate_eq)
open DLog.GramMatrix (Valid change)
open DLog.GramShortest (normSq first)

variable {n : ℕ}

private def tailGram (G : QMat (n + 1)) : QMat n := project G (coefficients G)

private theorem tail_apply (G : QMat (n + 1)) (i j : Fin n) :
    tailGram G i j = G i.succ j.succ - G i.succ 0 * (G 0 j.succ / G 0 0) := by
  simp [tailGram, project, coefficients]

private theorem head_pos {G : QMat (n + 1)} (hg : Valid G) : 0 < G 0 0 := by
  rw [← GramShortest.normSq_first G]
  exact GramShortest.normSq_pos hg (GramShortest.first_ne_zero (by omega))

private theorem gram_symm {G : QMat n} (hg : Valid G) (i j : Fin n) :
    G i j = G j i := by
  obtain ⟨F, _, hf⟩ := hg
  have h : castMatrix G = (castMatrix G)ᵀ := by
    rw [hf, transpose_mul, transpose_transpose]
  have he : (G i j : ℝ) = (G j i : ℝ) := congrArg (fun A => A i j) h
  exact_mod_cast he

private theorem tail_valid {G : QMat (n + 1)} (hg : Valid G) : Valid (tailGram G) := by
  obtain ⟨F, hf, he⟩ := hg
  obtain ⟨U, hu, hr⟩ := Triangular.triangularize hf
  have h : castMatrix G = (U * F)ᵀ * (U * F) := by
    rw [he, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul]
  have ht : Triangular.Positive ((U * F).submatrix Fin.succ Fin.succ) :=
    ⟨fun {_ _} hij => hr.upper (Fin.succ_lt_succ_iff.mpr hij), fun i => hr.diag i.succ⟩
  exact ⟨_, ht.det_pos.ne', projected_gram hr h⟩

private theorem change_swap (G : QMat n) (M : ZMat n) (i j : Fin n) :
    change G (M.submatrix id (Equiv.swap i j)) =
      (change G M).submatrix (Equiv.swap i j) (Equiv.swap i j) := by
  simp only [GramMatrix.change, tabulate_eq]
  rfl

private theorem change_extend_col (G : QMat (n + 1)) (c : Vector ℤ n) (M : ZMat n)
    (i : Fin (n + 1)) :
    change G (extend c M) i 0 =
      ∑ r, ((extend c M) r i : ℚ) * G r 0 := by
  simp only [GramMatrix.change, tabulate_eq, Matrix.mul_apply, Matrix.map_apply,
    transpose_apply, Int.coe_castRingHom]
  rw [Fin.sum_univ_succ]
  simp [extend]

private theorem change_extend_row (G : QMat (n + 1)) (c : Vector ℤ n) (M : ZMat n)
    (j : Fin (n + 1)) :
    change G (extend c M) 0 j =
      ∑ s, G 0 s * ((extend c M) s j : ℚ) := by
  simp only [GramMatrix.change, tabulate_eq, Matrix.mul_apply, Matrix.map_apply,
    transpose_apply, Int.coe_castRingHom]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fin.sum_univ_succ]
  simp [extend]

private theorem change_extend_head (G : QMat (n + 1)) (c : Vector ℤ n) (M : ZMat n) :
    change G (extend c M) 0 0 = G 0 0 := by
  rw [change_extend_col, Fin.sum_univ_succ]
  simp [extend]

/-- Projection removes the integral first-row corrections, including when
the suffix columns have already been exchanged. -/
private theorem tail_change {G : QMat (n + 1)} (hg : Valid G)
    (c : Vector ℤ n) (M : ZMat n) :
    tailGram (change G (extend c M)) = change (tailGram G) M := by
  have h0 := (head_pos hg).ne'
  ext i j
  rw [tail_apply, change_extend_head, change_extend_col, change_extend_row]
  simp only [GramMatrix.change, tabulate_eq, Matrix.mul_apply, Matrix.map_apply,
    transpose_apply, Int.coe_castRingHom, tail_apply]
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
  simp only [extend, of_apply, cons_val_zero, cons_val_succ]
  rw [mul_div_cancel_left₀ _ h0, sub_self, zero_add]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [cons_val_zero, cons_val_succ, mul_sub, Finset.sum_sub_distrib, ← mul_assoc,
    ← Finset.sum_mul]
  field_simp
  ring

private theorem change_extend_second {G : QMat (n + 2)} (hg : Valid G)
    (c : Vector ℤ (n + 1)) (M : ZMat (n + 1))
    (hu : M.BlockTriangular id) (hd : ∀ i, M i i = 1) :
    change G (extend c M) 1 1 =
      G 1 1 + (c.get 0 : ℚ) * (2 * G 0 1 + (c.get 0 : ℚ) * G 0 0) := by
  have hz (r : Fin n) : M r.succ 0 = 0 := hu (Fin.succ_pos r)
  simp [GramMatrix.change, Matrix.mul_apply, Fin.sum_univ_succ, extend, hd, hz,
    gram_symm hg 1 0]
  ring

private theorem swap_tail (c : Vector ℤ n) (M : ZMat n) (i j : Fin n) :
    (extend c M).submatrix id (Equiv.swap i.succ j.succ) =
      extend (Vector.ofFn fun t => c.get (Equiv.swap i j t))
        (M.submatrix id (Equiv.swap i j)) := by
  have h0 : Equiv.swap i.succ j.succ 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
  have hs (t : Fin n) : Equiv.swap i.succ j.succ t.succ = (Equiv.swap i j t).succ := by
    by_cases hi : t = i
    · subst t
      simp
    by_cases hj : t = j
    · subst t
      simp
    rw [Equiv.swap_apply_of_ne_of_ne (mt Fin.succ_inj.mp hi) (mt Fin.succ_inj.mp hj),
      Equiv.swap_apply_of_ne_of_ne hi hj]
  ext r s
  cases r using Fin.cases <;> cases s using Fin.cases <;> simp [extend, h0, hs]

private theorem potential_extend {G : QMat (n + 1)} (hg : Valid G)
    (c : Vector ℤ n) (M : ZMat n) :
    potential (change G (extend c M)) =
      G 0 0 ^ (n + 1) * potential (change (tailGram G) M) := by
  rw [potential, tabulate_eq, change_extend_head, ← tail_change hg]
  rfl

private theorem potential_pass (δ : ℚ) {G : QMat n} (hg : Valid G) :
    potential (change G (readTable (sweep δ G).cols)) = potential G := by
  induction n with
  | zero => rw [potential, potential]
  | succ n ih =>
    simp only [sweep, tabulate_eq, read_store]
    rw [potential_extend hg]
    conv_rhs => rw [potential, tabulate_eq]
    exact congrArg (_ * ·) (ih (tail_valid hg))

private theorem leading_swap_first (G : QMat (n + 2)) {t : ℕ} (ht : t ≤ n) :
    (GramData.leading (G.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)) (t + 2)).det =
      (GramData.leading G (t + 2)).det := by
  have hk : t + 2 ≤ n + 2 := by omega
  let f : Fin (t + 2) → Fin (n + 2) := Fin.castLE hk
  have hf (i : Fin (t + 2)) : Equiv.swap 0 1 (f i) = f (Equiv.swap 0 1 i) := by
    have h0 : f 0 = 0 := rfl
    have h1 : f 1 = 1 := rfl
    by_cases hi : i = 0
    · subst i
      rw [h0, Equiv.swap_apply_left, Equiv.swap_apply_left, h1]
    by_cases hj : i = 1
    · subst i
      rw [h1, Equiv.swap_apply_right, Equiv.swap_apply_right, h0]
    have hinj : Function.Injective f := Fin.castLE_injective hk
    rw [Equiv.swap_apply_of_ne_of_ne ((hinj.ne hi).trans_eq h0)
        ((hinj.ne hj).trans_eq h1), Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [GramData.leading, GramData.leading, dif_pos hk, dif_pos hk]
  refine Eq.trans ?_ (Matrix.det_submatrix_equiv_self (Equiv.swap 0 1) (G.submatrix f f))
  congr 1
  ext i j
  exact congrArg₂ (fun r s => G r s) (hf i) (hf j)


section Descent

private theorem first_drop {G : QMat (n + 2)} (hg : Valid G)
    (hs : Valid (G.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)))
    {δ : ℚ} (hv : G 1 1 < δ * G 0 0) :
    potential (G.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)) < δ * potential G := by
  have h₁ (A : QMat (n + 2)) : (GramData.leading A 1).det = A 0 0 := by
    rw [GramData.leading, dif_pos (by omega : 1 ≤ n + 2), det_fin_one]
    rfl
  have he :
      (∏ i ∈ Finset.range (n + 1), (GramData.leading
        (G.submatrix (Equiv.swap 0 1) (Equiv.swap 0 1)) (i + 2)).det) =
      ∏ i ∈ Finset.range (n + 1), (GramData.leading G (i + 2)).det :=
    Finset.prod_congr rfl fun i hi => leading_swap_first G (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hp : 0 < ∏ i ∈ Finset.range (n + 1), (GramData.leading G (i + 2)).det := by
    apply Finset.prod_pos
    intro i hi
    have := Finset.mem_range.mp hi
    exact leading_det_pos hg (by omega)
  rw [potential_eq_prod_leading hs, potential_eq_prod_leading hg, Finset.prod_range_succ' _ (n + 1),
    Finset.prod_range_succ' _ (n + 1),
    he, h₁, h₁, submatrix_apply, Equiv.swap_apply_left, mul_left_comm δ]
  exact mul_lt_mul_of_pos_left hv hp

/-- The two inequalities verified at each node. -/
private def Drop (δ : ℚ) (G : QMat n) (M : ZMat n) (i j : Fin n) : Prop :=
  let S := M.submatrix id (Equiv.swap i j)
  potential (change G S) < δ * potential G ∧
    normSq (change G S) (first n) ≤ normSq G (first n)

private theorem head_violation {δ : ℚ} (hδ : δ ≤ 1) {G : QMat (n + 2)} (hg : Valid G)
    (c : Vector ℤ (n + 1)) (M : ZMat (n + 1))
    (hu : M.BlockTriangular id) (hd : ∀ i, M i i = 1)
    (he : readTable (sweep δ G).cols = extend c M)
    (hv : G 1 1 + (c.get 0 : ℚ) * (2 * G 0 1 + (c.get 0 : ℚ) * G 0 0) < δ * G 0 0) :
    Drop δ G (extend c M) 0 1 := by
  have hm : IsUnit (extend c M) := by
    rw [← he, isUnit_iff_isUnit_det, sweep_det]
    exact isUnit_one
  have hs := hg.change (swap_isUnit hm 0 1)
  rw [change_swap] at hs
  have ht : change G (extend c M) 1 1 < δ * change G (extend c M) 0 0 := by
    rw [change_extend_head, change_extend_second hg c M hu hd]
    exact hv
  have hp := first_drop (hg.change hm) hs ht
  have hpot := potential_pass δ hg
  rw [he] at hpot
  rw [hpot] at hp
  simp only [Drop, change_swap, GramShortest.normSq_first, submatrix_apply, Equiv.swap_apply_left]
  rw [change_extend_head] at ht
  exact ⟨hp, ht.le.trans (mul_le_of_le_one_left (head_pos hg).le hδ)⟩

private theorem tail_violation {δ : ℚ} {G : QMat (n + 1)} (hg : Valid G)
    (c : Vector ℤ n) (M : ZMat n) {i j : Fin n} (hv : Drop δ (tailGram G) M i j) :
    Drop δ G (extend c M) i.succ j.succ := by
  simp only [Drop, swap_tail, GramShortest.normSq_first, change_extend_head, le_refl, and_true]
  rw [potential_extend hg]
  have he : potential G = G 0 0 ^ (n + 1) * potential (tailGram G) := by
    rw [potential, tabulate_eq]
    rfl
  rw [he, mul_left_comm δ]
  exact mul_lt_mul_of_pos_left hv.1 (pow_pos (head_pos hg) _)

private theorem sweep_drop {δ : ℚ} (hδ : δ ≤ 1) {G : QMat n} (hg : Valid G)
    {i j : Fin n} (hv : (sweep δ G).violation = some (i, j)) :
    Drop δ G (readTable (sweep δ G).cols) i j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero => simp [sweep, firstViolation] at hv
    | succ n =>
      let T := tailGram G
      let M := readTable (sweep δ T).cols
      let c := corrections (coefficients G) M
      have he : readTable (sweep δ G).cols = extend c M := by
        rw [sweep]
        simp only [read_store, tabulate_eq]
        rfl
      rw [he]
      rw [sweep] at hv
      simp only [tabulate_eq] at hv
      change firstViolation δ G c (sweep δ T).violation = some (i, j) at hv
      rw [firstViolation] at hv
      dsimp only at hv
      split at hv
      · rename_i ht
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
        obtain ⟨hu, hd⟩ := sweep_upper δ T
        exact head_violation hδ hg c M hu hd he ht
      · obtain ⟨⟨a, b⟩, hab, h⟩ := Option.map_eq_some_iff.mp hv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact tail_violation hg c M (ih (tail_valid hg) hab)

/-- A failed adjacent test reduces the potential by the tested factor,
and the squared norm of the leading vector never increases. -/
theorem violation_drop_of_le_one {δ : ℚ} (hδ : δ ≤ 1) {G : QMat n} (hg : Valid G)
    {i j : Fin n} (hv : (sweep δ G).violation = some (i, j)) :
    let M := (readTable (sweep δ G).cols).submatrix id (Equiv.swap i j)
    potential (change G M) < δ * potential G ∧
      normSq (change G M) (first n) ≤ normSq G (first n) :=
  sweep_drop hδ hg hv

/-- The LLL step at Lovász parameter three quarters. -/
theorem violation_drop {G : QMat n} (hg : Valid G)
    {i j : Fin n} (hv : (sweep (3 / 4) G).violation = some (i, j)) :
    let M := (readTable (sweep (3 / 4) G).cols).submatrix id (Equiv.swap i j)
    potential (change G M) < (3 / 4) * potential G ∧
      normSq (change G M) (first n) ≤ normSq G (first n) :=
  violation_drop_of_le_one (by norm_num : (3 / 4 : ℚ) ≤ 1) hg hv

end Descent

end DLog.RationalLLL
