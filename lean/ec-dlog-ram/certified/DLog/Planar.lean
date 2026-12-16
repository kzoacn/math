/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/Planar.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.ReductionSpec

/-!
# Exactness of the executable planar Gauss reduction

A pass size-reduces the second column and swaps if its squared length is
strictly smaller. Every swap either contracts the leading Gram entry by
a factor of at most 3/4 or forces the very next pass to finish. Clearing
denominators gives a uniform integer lower bound on the leading entry.
-/

namespace DLog.RationalLLL

open Matrix DLog.Triangular DLog.Segment
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.FastMatrix (tabulate tabulate_eq)

private theorem first_pos {G : QMat 2} (hg : Valid G) : 0 < G 0 0 := by
  rw [← GramShortest.normSq_first G]
  exact GramShortest.normSq_pos hg (GramShortest.first_ne_zero (by decide))

private theorem gram_symm {G : QMat 2} (hg : Valid G) : G 1 0 = G 0 1 := by
  obtain ⟨F, _, h⟩ := hg
  have he : (castMatrix G)ᵀ = castMatrix G := by rw [h, transpose_mul, transpose_transpose]
  apply Rat.cast_injective (α := ℝ)
  exact congrArg (fun M => M (0 : Fin 2) (1 : Fin 2)) he

private theorem change_right (G : QMat 2) (M N : ZMat 2) :
    change G (M * N) = change (change G M) N := by
  simp only [change, tabulate_eq, Matrix.map_mul, transpose_mul, Matrix.mul_assoc]

private theorem change_one (G : QMat 2) : change G 1 = G := by
  have h : (1 : ZMat 2).map (Int.castRingHom ℚ) = 1 := (Int.castRingHom ℚ).mapMatrix.map_one
  simp only [change, tabulate_eq, h, transpose_one, one_mul, mul_one]

private def sized (G : QMat 2) : QMat 2 := change G (sizeReduce G)
private def swapped (G : QMat 2) : ZMat 2 := (sizeReduce G).submatrix id (Equiv.swap 0 1)

private theorem swapped_unit (G : QMat 2) : IsUnit (swapped G) :=
  swap_isUnit (sizeReduce_isUnit _) _ _

private theorem swapped_change (G : QMat 2) :
    change G (swapped G) = (sized G).submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) := by
  simp only [sized, swapped, change, tabulate_eq]
  ext i j
  rfl

private theorem size_entries {G : QMat 2} (hg : Valid G) :
    let z : ℚ := sizeReduce G 0 1
    sized G 0 0 = G 0 0 ∧ sized G 0 1 = G 0 1 + G 0 0 * z ∧
    sized G 1 1 = G 1 1 + z * (2 * G 0 1 + z * G 0 0) := by
  obtain ⟨hu, hd⟩ := sizeReduce_upper G
  have hz : sizeReduce G 1 0 = 0 := hu (show (0 : Fin 2) < 1 by decide)
  simp only [sized, change, tabulate_eq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    transpose_apply, hz, hd, Int.coe_castRingHom, Int.cast_one, Int.cast_zero, zero_mul,
    mul_zero, one_mul, mul_one, add_zero, gram_symm hg, true_and]
  constructor <;> ring

private theorem size_shift (G : QMat 2) : sizeReduce G 0 1 = -round (G 0 1 / G 0 0) := by
  rw [sizeReduce_succ]
  simp only [extend, Matrix.of_apply, cons_val_zero, cons_val_one, corrections_apply,
    Fin.sum_univ_one, coefficients, DLog.FastMatrix.get_ofFn, Fin.succ_zero_eq_one,
    (sizeReduce_upper _).2, Int.cast_one, mul_one]

private theorem size_small {G : QMat 2} (hg : Valid G) : 2 * |sized G 0 1| ≤ G 0 0 := by
  have ha := first_pos hg
  have he : sized G 0 1 = G 0 0 * (G 0 1 / G 0 0 - round (G 0 1 / G 0 0)) := by
    rw [(size_entries hg).2.1, size_shift, Int.cast_neg, mul_sub, mul_div_cancel₀ _ ha.ne']
    ring
  rw [he, abs_mul, abs_of_pos ha]
  linarith [mul_le_mul_of_nonneg_left (abs_sub_round (G 0 1 / G 0 0)) ha.le]

/-- A pass chooses the same shear regardless of the swapping threshold. -/
private theorem sweep_size (δ : ℚ) {n : ℕ} (G : QMat n) :
    readTable (sweep δ G).cols = sizeReduce G := by
  induction n with
  | zero => simp only [sizeReduce, sweep, read_store]
  | succ n ih =>
    rw [sweep, sizeReduce_succ]
    simp only [read_store, ih, tabulate_eq]

private theorem swap_test {G : QMat 2} (hg : Valid G) :
    (sweep 1 G).violation =
      if sized G 1 1 < G 0 0 then some (0, 1) else none := by
  rw [(size_entries hg).2.2, ← sweep_size 1]
  simp only [sweep, firstViolation, read_store, extend, Matrix.of_apply, cons_val_zero,
    cons_val_one, one_mul, Option.map_none]

private theorem iterate_step {G : QMat 2} (hg : Valid G) (T : ZMat 2) (k : ℕ) :
    readTable (iterate 1 (k + 1) G T) =
      if sized G 1 1 < G 0 0 then
        readTable (iterate 1 k (change G (swapped G)) (T * swapped G))
      else T * sizeReduce G := by
  rw [iterate]
  simp only [swap_test hg, sweep_size]
  by_cases h : sized G 1 1 < G 0 0 <;>
    simp only [h, ↓reduceIte, read_store, sparseMul_int, sparseChange_eq, tabulate_eq, swapped]

/-- Clearing denominators is stable under every integral change of basis. -/
private def Clears (d : ℕ) (G : QMat 2) : Prop :=
  ∃ Z : ZMat 2, (d : ℚ) • G = Z.map (Int.castRingHom ℚ)

private theorem Clears.change {d : ℕ} {G : QMat 2} (h : Clears d G) (M : ZMat 2) :
    Clears d (GramMatrix.change G M) := by
  obtain ⟨Z, hz⟩ := h
  refine ⟨Mᵀ * Z * M, ?_⟩
  simp only [GramMatrix.change, tabulate_eq, Matrix.map_mul, transpose_map]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, hz]

private theorem denominator_two (G : QMat 2) :
    denominator G =
      (((Nat.lcm 1 (G 0 0).den).lcm (G 0 1).den).lcm (G 1 0).den).lcm (G 1 1).den := by
  rfl

private theorem denominator_pos (G : QMat 2) : 0 < denominator G := by
  rw [denominator_two]
  repeat' first | apply Nat.lcm_pos | exact Rat.den_pos _ | exact Nat.one_pos

private theorem denominator_clears (G : QMat 2) : Clears (denominator G) G := by
  have hd (i j : Fin 2) : (G i j).den ∣ denominator G := by
    rw [denominator_two]
    fin_cases i <;> fin_cases j
    · exact (((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans
        (Nat.dvd_lcm_left _ _)).trans (Nat.dvd_lcm_left _ _)
    · exact ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)).trans (Nat.dvd_lcm_left _ _)
    · exact (Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _)
    · exact Nat.dvd_lcm_right _ _
  choose m hm using hd
  refine ⟨of fun i j => (m i j : ℤ) * (G i j).num, ?_⟩
  ext i j
  change (denominator G : ℚ) * G i j = (((m i j : ℤ) * (G i j).num : ℤ) : ℚ)
  rw [hm i j, Nat.cast_mul, mul_comm _ (m i j : ℚ), mul_assoc, Rat.den_mul_eq_num]
  push_cast
  rfl

private theorem cleared_first {d : ℕ} {G : QMat 2} (hd : 0 < d) (hg : Valid G)
    (h : Clears d G) : 1 ≤ (d : ℚ) * G 0 0 := by
  obtain ⟨Z, hz⟩ := h
  have he : (d : ℚ) * G 0 0 = (Z 0 0 : ℚ) := congrArg (fun M => M 0 0) hz
  have hp : 0 < (d : ℚ) * G 0 0 := mul_pos (by exact_mod_cast hd) (first_pos hg)
  rw [he] at hp ⊢
  have hi : 0 < Z 0 0 := by exact_mod_cast hp
  exact_mod_cast (show 1 ≤ Z 0 0 from hi)

private theorem potential_two (A : QMat 2) (ha : A 0 0 ≠ 0) :
    potential A = A 0 0 * A.det := by
  simp only [potential, tabulate_eq, project, coefficients, Matrix.of_apply, DLog.FastMatrix.get_ofFn,
    Fin.succ_zero_eq_one, Matrix.det_fin_two, mul_one]
  change A 0 0 ^ 2 * (A 1 1 - A 1 0 * (A 0 1 / A 0 0)) ^ 1 = _
  rw [pow_one, sq, mul_assoc, mul_sub, mul_left_comm (A 0 0) (A 1 0), mul_div_cancel₀ _ ha]
  ring

private theorem gram_det_pos {G : QMat 2} (hg : Valid G) : 0 < G.det := by
  obtain ⟨F, hf, hg⟩ := hg
  have hp : (0 : ℝ) < (G.det : ℝ) := by
    rw [RationalGeometry.cast_det, hg, det_mul, det_transpose, ← sq]
    exact sq_pos_of_ne_zero hf
  exact_mod_cast hp

/-- For a cleared binary form the initial integer potential is at least
the cleared squared length of the first column. -/
private theorem potential_lower {G : QMat 2} (hg : Valid G) {d : ℕ} (hd : 0 < d)
    (hc : Clears d G) :
    (d : ℚ) * G 0 0 ≤ ((potential ((d : ℚ) • G)).num.natAbs : ℚ) := by
  obtain ⟨Z, hz⟩ := hc
  let A := (d : ℚ) • G
  have h0 : 0 < A 0 0 := mul_pos (by exact_mod_cast hd) (first_pos hg)
  have ha : A 0 0 = (Z 0 0 : ℚ) := congrArg (fun M => M 0 0) hz
  have he : A.det = (Z.det : ℚ) := by
    rw [show A = _ from hz]
    exact ((Int.castRingHom ℚ).map_det Z).symm
  have hp : 0 < A.det := by
    rw [show A = _ from rfl, Matrix.det_smul]
    exact mul_pos (pow_pos (by exact_mod_cast hd) _) (gram_det_pos hg)
  have hi : 0 < Z.det := by rw [he] at hp; exact_mod_cast hp
  have h1 : 1 ≤ A.det := by rw [he]; exact_mod_cast (show 1 ≤ Z.det from hi)
  change A 0 0 ≤ ((potential A).num.natAbs : ℚ)
  rw [potential_two A h0.ne']
  apply (le_mul_of_one_le_right h0.le h1).trans
  rw [ha, he, ← Int.cast_mul, Rat.num_intCast]
  rw [← Int.cast_natCast]
  exact Int.cast_le.mpr Int.le_natAbs

private theorem fuel_bound {G : QMat 2} (hg : Valid G) :
    ∃ k : ℕ, fuel G = k + 1 ∧ (denominator G : ℚ) * G 0 0 < (4 / 3 : ℚ) ^ k := by
  let p := (potential ((denominator G : ℚ) • G)).num.natAbs
  refine ⟨3 * (p.log2 + 1) + 2, ?_, ?_⟩
  · simp only [fuel, tabulate_eq, p]
  calc
    _ ≤ (p : ℚ) := potential_lower hg (denominator_pos G) (denominator_clears G)
    _ < (2 : ℚ) ^ (p.log2 + 1) := by exact_mod_cast (Nat.lt_log2_self (n := p))
    _ ≤ ((4 / 3 : ℚ) ^ 3) ^ (p.log2 + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)

/-- The size and length tests on a positive binary Gram matrix. -/
def gaussCheck (G : QMat 2) : Bool :=
  decide (2 * |G 0 1| ≤ G 0 0 ∧ G 0 0 ≤ G 1 1)

/-- If a swap reduces the leading squared length by less than one quarter,
then even the best integral shear on the new second column cannot shorten
it below the new first. The case of a nonzero integer uses `1 ≤ |z|`. -/
private theorem last_swap_bound {a b c : ℚ} (ha : 0 < a) (hab : 2 * |b| ≤ c)
    (hlo : a ≤ c) (hhi : c ≤ 2 * a) (z : ℤ) :
    a ≤ c + (z : ℚ) * (2 * b + z * a) := by
  by_cases hz : z = 0
  · simpa only [hz, Int.cast_zero, zero_mul, add_zero] using hlo
  have h1 : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hz
  have h2 : 0 ≤ (|(z : ℚ)| + 1) * a - c := by
    nlinarith [mul_le_mul_of_nonneg_right h1 ha.le]
  have h3 := mul_nonneg (sub_nonneg.mpr h1) h2
  have h4 := mul_le_mul_of_nonneg_left hab (abs_nonneg (z : ℚ))
  have h5 := neg_abs_le ((z : ℚ) * b)
  rw [abs_mul] at h5
  linarith [show |(z : ℚ)| ^ 2 * a = (z : ℚ) ^ 2 * a by rw [sq_abs]]

private theorem last_swap {G : QMat 2} (hg : Valid G)
    (hs : sized G 1 1 < G 0 0) (hl : 3 * G 0 0 ≤ 4 * sized G 1 1) :
    let H := change G (swapped G)
    H 0 0 ≤ sized H 1 1 := by
  let H := change G (swapped G)
  have hh : Valid H := hg.change (swapped_unit G)
  have h00 : H 0 0 = sized G 1 1 := by simp [H, swapped_change]
  have h01 : H 0 1 = sized G 0 1 := by
    simpa [H, swapped_change, sized] using gram_symm (hg.change (sizeReduce_isUnit G))
  have h11 : H 1 1 = G 0 0 := by
    simpa [H, swapped_change] using (size_entries hg).1
  change H 0 0 ≤ sized H 1 1
  rw [(size_entries hh).2.2]
  apply last_swap_bound (first_pos hh)
  · rw [h01, h11]
    exact size_small hg
  · rw [h00, h11]
    exact hs.le
  · rw [h00, h11]
    linarith

private theorem stop_pass {G B : QMat 2} {T : ZMat 2} (hg : Valid G)
    (he : change B T = G) (h : G 0 0 ≤ sized G 1 1) (k : ℕ) :
    gaussCheck (change B (readTable (iterate 1 (k + 1) G T))) = true := by
  rw [iterate_step hg, if_neg (not_lt.mpr h), change_right, he]
  change gaussCheck (sized G) = true
  simp only [gaussCheck, decide_eq_true_eq, (size_entries hg).1]
  exact ⟨size_small hg, h⟩

/-- The induction reserves one final pass after any last weak contraction. -/
private theorem iterate_gauss {d : ℕ} (hd : 0 < d) (B : QMat 2) (k : ℕ)
    {G : QMat 2} {T : ZMat 2} (hg : Valid G) (he : change B T = G)
    (hc : Clears d G) (hk : (d : ℚ) * G 0 0 < (4 / 3 : ℚ) ^ k) :
    gaussCheck (change B (readTable (iterate 1 (k + 1) G T))) = true := by
  induction k generalizing G T with
  | zero =>
    rw [pow_zero] at hk
    exact ((cleared_first hd hg hc).not_gt hk).elim
  | succ k ih =>
    by_cases hs : sized G 1 1 < G 0 0
    · rw [iterate_step hg, if_pos hs]
      let H := change G (swapped G)
      have hh : Valid H := hg.change (swapped_unit G)
      have he' : change B (T * swapped G) = H := by rw [change_right, he]
      by_cases hl : 3 * G 0 0 ≤ 4 * sized G 1 1
      · exact stop_pass hh he' (last_swap hg hs hl) k
      · apply ih hh he' (hc.change _)
        have h00 : H 0 0 = sized G 1 1 := by simp [H, swapped_change]
        rw [h00]
        rw [pow_succ] at hk
        have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
        linarith [mul_lt_mul_of_pos_left (lt_of_not_ge hl) hd']
    · exact stop_pass hg he (le_of_not_gt hs) _

/-- Every valid input reaches a size-reduced basis with ordered column
lengths within the fuel supplied to the actual executable procedure. -/
theorem gauss_check {G : QMat 2} (hg : Valid G) :
    gaussCheck (change G (gauss G)) = true := by
  obtain ⟨k, he, hk⟩ := fuel_bound hg
  simp only [gauss, run, tabulate_eq, he]
  exact iterate_gauss (denominator_pos G) G k hg (change_one G) (denominator_clears G) hk

private theorem binary_form {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) :
    (1 : ℝ) ≤ (x : ℝ) ^ 2 - |(x : ℝ)| * |(y : ℝ)| + (y : ℝ) ^ 2 := by
  have hpos : 0 < x ^ 2 + y ^ 2 := by
    rcases h with hx | hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
  have hsum := sq_nonneg (|x| - |y|)
  have hbound : 0 < x ^ 2 - |x| * |y| + y ^ 2 := by
    rw [sub_sq, sq_abs, sq_abs] at hsum
    linarith
  have h' : 1 ≤ x ^ 2 - |x| * |y| + y ^ 2 := hbound
  exact_mod_cast h'

private theorem quadratic_bound {a b c : ℝ} (ha : 0 < a) (hb : |b| ≤ a / 2)
    (hc : a ^ 2 ≤ b ^ 2 + c ^ 2) {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) :
    a ^ 2 ≤ (a * x + b * y) ^ 2 + (c * y) ^ 2 := by
  have h₁ := mul_le_mul_of_nonneg_left (binary_form h) (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_right hc (sq_nonneg (y : ℝ))
  have h₃ : -(a ^ 2 * |(x : ℝ)| * |(y : ℝ)|) ≤ 2 * a * x * b * y := by
    apply le_trans _ (neg_abs_le _)
    rw [neg_le_neg_iff]
    simp only [abs_mul, abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h₄ := mul_le_mul_of_nonneg_left hb
      (show 0 ≤ 2 * a * |(x : ℝ)| * |(y : ℝ)| by positivity)
    linarith
  linarith

private theorem planar_min {R : Mat 2} (hr : Positive R) (hb : |R 0 1| ≤ R 0 0 / 2)
    (hc : R 0 0 ^ 2 ≤ R 0 1 ^ 2 + R 1 1 ^ 2) : MinLength R (R 0 0) := by
  intro z hz
  have hne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra! h
    apply hz
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hz0 : R 1 0 = 0 := hr.upper (show (0 : Fin 2) < 1 by decide)
  simp only [Fin.sum_univ_two, point, mulVec, dotProduct, hz0, zero_mul, zero_add]
  exact quadratic_bound (hr.diag 0) hb hc hne

private theorem one_min (R : Mat 1) : MinLength R (R 0 0) := by
  intro z hz
  have hz0 : z 0 ≠ 0 := by
    intro h
    apply hz
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  have hone : (1 : ℝ) ≤ |(z 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
  have hsq : (1 : ℝ) ≤ (z 0 : ℝ) ^ 2 := by
    simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one hone 2
  simp only [Fin.sum_univ_one, point, mulVec, dotProduct, mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) hsq

theorem projected_of_gauss {R : Mat 2} (hr : Positive R) (hb : |R 0 1| ≤ R 0 0 / 2)
    (hc : R 0 0 ^ 2 ≤ R 0 1 ^ 2 + R 1 1 ^ 2) : ProjectedShortest R := by
  intro k d e i hi
  have hk : k ≤ 1 := by omega
  interval_cases k
  · obtain rfl : d = 2 := by omega
    have h : back 0 2 (e ▸ R) = R := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    dsimp only
    rw [h, show i = 0 from Fin.ext hi]
    exact planar_min hr hb hc
  · obtain rfl : d = 1 := by omega
    rw [show i = 0 from Fin.ext hi]
    exact one_min _

/-- The rational test implies both geometric conclusions in positive QR coordinates. -/
theorem gaussCheck_spec {G : QMat 2} {R : Mat 2} (hr : Positive R)
    (hg : castMatrix G = Rᵀ * R) (h : gaussCheck G = true) :
    ProjectedShortest R ∧ SizeReduction.SizeReduced R := by
  have h' : 2 * |(G 0 1 : ℝ)| ≤ (G 0 0 : ℝ) ∧ (G 0 0 : ℝ) ≤ (G 1 1 : ℝ) := by
    simp only [gaussCheck, decide_eq_true_eq] at h
    exact_mod_cast h
  have hz0 : R 1 0 = 0 := hr.upper (show (0 : Fin 2) < 1 by decide)
  have hentry (i j : Fin 2) : (G i j : ℝ) = R 0 i * R 0 j + R 1 i * R 1 j := by
    change castMatrix G i j = _
    rw [hg, Matrix.mul_apply, Fin.sum_univ_two]
    rfl
  simp only [hentry, hz0, zero_mul, add_zero, abs_mul, abs_of_pos (hr.diag 0)] at h'
  have hb : |R 0 1| ≤ R 0 0 / 2 := by
    apply (mul_le_mul_iff_right₀ (hr.diag 0)).mp
    linarith [h'.1]
  refine ⟨projected_of_gauss hr hb (by linarith [h'.2]), ?_⟩
  intro i j hij
  have hi : i = 0 := by omega
  have hj : j = 1 := by omega
  rwa [hi, hj]

/-- The actual planar Gauss procedure terminates within the stated fuel
and returns a size-reduced HKZ basis on every valid rational Gram matrix. -/
theorem planar : ReductionSpec.Planar := by
  intro G hg
  obtain ⟨F, hf, h⟩ := hg.change (gauss_isUnit G)
  obtain ⟨U, hu, hp⟩ := triangularize hf
  have he : castMatrix (change G (gauss G)) = (U * F)ᵀ * (U * F) := by
    rw [h, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul]
  exact ⟨U * F, hp, he, gaussCheck_spec hp he (gauss_check hg)⟩

end DLog.RationalLLL
