/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/KannanTail.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.ReductionBasics

/-!
# Lifting a Kannan suffix reduction

The projected Gram matrix determines the rotation of the reduced suffix.
Lifting this rotation fixes the leading column. The final upper unitriangular
size reduction acts on the suffix by another upper unitriangular matrix.
-/

namespace DLog.ReductionSpec

open Matrix DLog.Triangular DLog.Segment DLog.SizeReduction
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Realization (ZMat castMat)
open DLog.GramMatrix (Valid change)
open DLog.GramShortest (search)

variable {n : ℕ}

private theorem positive_gram {G : QMat n} (hg : Valid G) :
    ∃ R : Mat n, Positive R ∧ castMatrix G = Rᵀ * R := by
  obtain ⟨F, hf, h⟩ := hg
  obtain ⟨U, hu, hp⟩ := triangularize hf
  exact ⟨U * F, hp, by rw [h, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ,
    hu, Matrix.one_mul]⟩

private theorem rotate_of_gram {A B : Mat n} (hb : Positive B)
    (h : Bᵀ * B = Aᵀ * A) : ∃ U : Mat n, Uᵀ * U = 1 ∧ U * A = B := by
  have ha : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have he := congrArg Matrix.det h
    rw [det_mul, det_mul, det_transpose, h0, mul_zero] at he
    exact (mul_ne_zero hb.det_pos.ne' hb.det_pos.ne') he
  refine ⟨B * A⁻¹, ?_, by rw [Matrix.mul_assoc, nonsing_inv_mul _ ha, Matrix.mul_one]⟩
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, h,
    Matrix.mul_assoc Aᵀ, mul_nonsing_inv _ ha, Matrix.mul_one,
    ← transpose_mul, mul_nonsing_inv _ ha, transpose_one]

private theorem cast_extend (M : ZMat n) : castMat (HKZ.extend M) = HKZ.extend (castMat M) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [HKZ.extend, castMat]

private theorem lift_tail {G : QMat (n+1)} {A : Mat (n+1)} (ha : Positive A)
    (hg : castMatrix G = Aᵀ * A) {M : ZMat n} (hm : IsUnit M)
    (ht : Reduced (change (Kannan.project G) M)) :
    ∃ C : Mat (n+1), Positive C ∧
      castMatrix (change G (Kannan.onTail M)) = Cᵀ * C ∧
      ProjectedShortest (HKZ.tailBlock C) ∧ C 0 0 = A 0 0 := by
  obtain ⟨B, hb, hgB, hs, _⟩ := ht
  have h : Bᵀ * B = (HKZ.tailBlock A * castMat M)ᵀ * (HKZ.tailBlock A * castMat M) := by
    rw [← hgB, GramMatrix.cast_change, ExactReduction.project_gram ha hg, transpose_mul]
    simp only [Matrix.mul_assoc]
  obtain ⟨U, hu, he⟩ := rotate_of_gram hb h
  let C := HKZ.extend U * (A * castMat (HKZ.extend M))
  have hzero (i : Fin n) : A i.succ 0 = 0 := ha.upper (Fin.succ_pos i)
  have hhead : C 0 0 = A 0 0 := by
    simp only [C, cast_extend, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [HKZ.extend]
  have hcol (i : Fin n) : C i.succ 0 = 0 := by
    simp only [C, cast_extend, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [HKZ.extend, hzero]
  have htail : HKZ.tailBlock C = B := by
    rw [← he]
    ext i j
    simp only [C, cast_extend, HKZ.tailBlock, submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [HKZ.extend]
  rw [← htail] at hb hs
  refine ⟨C, ⟨?_, ?_⟩, ?_, hs, hhead⟩
  · intro i j hij
    cases i using Fin.cases with
    | zero => exact (Fin.not_lt_zero j hij).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact hcol i
      | succ j => exact hb.upper (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    cases i using Fin.cases with
    | zero => rw [hhead]; exact ha.diag 0
    | succ i => exact hb.diag i
  · rw [ExactReduction.onTail_eq]
    exact GramMatrix.gram_act hg (⟨_, _, HKZ.extend_isUnit hm, HKZ.extend_orthogonal hu⟩ :
      Canonical.Change _)

private theorem tail_projected_mul {A : Mat (n+1)} (ha : Positive A)
    {M : ZMat (n+1)} (hu : M.BlockTriangular id) (hd : ∀ i, M i i = 1)
    (ht : ProjectedShortest (HKZ.tailBlock A)) :
    ProjectedShortest (HKZ.tailBlock (A * castMat M)) := by
  let N := M.submatrix Fin.succ Fin.succ
  have hm : HKZ.tailBlock (A * castMat M) = HKZ.tailBlock A * castMat N := by
    ext i j
    have hz : A i.succ 0 = 0 := ha.upper (Fin.succ_pos i)
    rw [HKZ.tailBlock, submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      hz, zero_mul, zero_add]
    rfl
  rw [hm]
  exact projected_mul (HKZ.tailBlock_positive ha)
    (fun {_ _} h => hu (Fin.succ_lt_succ_iff.mpr h)) (fun i => hd i.succ) ht

private theorem size_tail_spec {G : QMat (n+1)} {C : Mat (n+1)} (hc : Positive C)
    (hg : castMatrix G = Cᵀ * C) (ht : ProjectedShortest (HKZ.tailBlock C)) :
    IsUnit (RationalLLL.sizeReduce G) ∧ Tail (change G (RationalLLL.sizeReduce G)) ∧
      change G (RationalLLL.sizeReduce G) 0 0 = G 0 0 := by
  rw [RationalLLL.sizeReduce_eq hc hg]
  obtain ⟨hm, hu, hd, hp, he, hs, _⟩ := matrix_spec C hc
  let N := SizeReduction.matrix C hc
  have hgram : castMatrix (change G N) = (C * castMat N)ᵀ * (C * castMat N) := by
    rw [GramMatrix.cast_change, hg, transpose_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨hm, ⟨_, hp, hgram, tail_projected_mul hc hu hd ht, hs⟩, ?_⟩
  apply Rat.cast_injective (α := ℝ)
  rw [QuasiNodes.gram_zero hp hgram, QuasiNodes.gram_zero hc hg, he]

private theorem save_finished (M : ZMat n) (f : Bool) : (Kannan.save M f).finished = f := rfl

/-- A successful lower-dimensional reduction fixes the leading squared
length and gives all the projected minima after the first position. -/
theorem tailStep_spec {red : QMat n → Kannan.Step n} (hr : Correct red)
    {G : QMat (n+1)} (hg : Valid G) {x : Kannan.Step (n+1)} (hx : IsUnit x.matrix)
    (hxf : x.finished = true) :
    let y := Kannan.tailStep red G x
    y.finished = true ∧ IsUnit y.matrix ∧ Tail (change G y.matrix) ∧
      change G y.matrix 0 0 = change G x.matrix 0 0 := by
  let H := change G x.matrix
  let T := red (Kannan.project H)
  obtain ⟨A, ha, hgram⟩ := positive_gram (hg.change hx)
  have hv : Valid (Kannan.project H) :=
    ⟨_, (HKZ.tailBlock_positive ha).det_pos.ne', ExactReduction.project_gram ha hgram⟩
  obtain ⟨hf, hm, ht⟩ := hr _ hv
  obtain ⟨C, hc, he, hk, hhead⟩ := lift_tail ha hgram hm ht
  let M := x.matrix * Kannan.onTail T.matrix
  have hu : IsUnit M := hx.mul (Kannan.onTail_unit hm)
  have hC : castMatrix (change G M) = Cᵀ * C := by
    rw [show M = x.matrix * Kannan.onTail T.matrix from rfl, change_mul]
    exact he
  obtain ⟨hn, htail, heq⟩ := size_tail_spec hc hC hk
  have he' : change G M 0 0 = H 0 0 := by
    apply Rat.cast_injective (α := ℝ)
    rw [QuasiNodes.gram_zero hc hC, QuasiNodes.gram_zero ha hgram, hhead]
  simp only [Kannan.tailStep, save_finished, Kannan.save_matrix, FastMatrix.tabulate_eq]
  refine ⟨by rw [hxf, hf]; rfl, hu.mul hn, ?_⟩
  rw [change_mul G M]
  exact ⟨htail, heq.trans he'⟩

private theorem back_cast {k d : ℕ} (e : n = k + d) (A : Mat n) (i j : Fin d) :
    back k d (e ▸ A) i j =
      A ((Fin.natAdd k i).cast e.symm) ((Fin.natAdd k j).cast e.symm) := by
  subst n
  rfl

/-- A minimum for the full lattice and the suffix conditions after one
projection give the conditions for all suffixes. -/
private theorem projected_succ {A : Mat (n + 1)} (hm : MinLength A (A 0 0))
    (ht : ProjectedShortest (HKZ.tailBlock A)) : ProjectedShortest A := by
  intro k d e i hi
  dsimp only
  cases k with
  | zero =>
    have hd : d = n + 1 := by omega
    subst d
    have h : back 0 (n + 1) (e ▸ A) = A := by
      ext j l
      rw [back_cast]
      congr 1 <;> apply Fin.ext <;> simp
    rw [h, show i = 0 from Fin.ext hi]
    exact hm
  | succ k =>
    have en : n = k + d := by omega
    have h : back (k + 1) d (e ▸ A) = back k d (en ▸ HKZ.tailBlock A) := by
      ext j l
      rw [back_cast, back_cast, HKZ.tailBlock, submatrix_apply]
      congr 1 <;> apply Fin.ext <;> simp [Nat.succ_add]
    rw [h]
    exact ht k d en i hi

/-- A reduced projected suffix and a shortest first column together give
the full HKZ property. -/
theorem Tail.reduced_of_head {G : QMat (n+1)} (ht : Tail G) (hh : Head G) : Reduced G := by
  obtain ⟨R, hp, hg, hk, hs⟩ := ht
  refine ⟨R, hp, hg, projected_succ ?_ hk, hs⟩
  intro z hz
  have h := hh z hz
  rw [GramShortest.normSq_first, ← Rat.cast_le (K := ℝ), QuasiNodes.gram_zero hp hg,
    GramShortest.normSq_cast hg, SplitGeometry.squared, dotProduct] at h
  simpa only [sq] using h

private theorem firstMatrix_head {G : QMat (n+1)} (hg : Valid G) :
    Head (change G (ExactReduction.firstMatrix G)) := by
  let M := ExactReduction.firstMatrix G
  have he : M *ᵥ GramShortest.first (n+1) = search G := by
    rw [← ExactReduction.first_column hg]
    ext i
    simp [M, mulVec, dotProduct, GramShortest.first]
  intro z hz
  rw [normSq_change, normSq_change, he]
  exact (GramShortest.search_spec hg (Nat.succ_pos n)).2 _ (fun e =>
    hz (mulVec_injective_of_isUnit (ExactReduction.first_unit G) (e.trans (mulVec_zero M).symm)))

private theorem head_transfer {G : QMat (n+1)} (hg : Valid G) {M N : ZMat (n+1)}
    (hm : IsUnit M) (hn : IsUnit N) (hh : Head (change G M))
    (he : change G N 0 0 = change G M 0 0) : Head (change G N) := by
  intro z hz
  have h := minimumSq_le (hg.change hn) (Nat.succ_pos n) z hz
  rw [minimumSq_change hg (Nat.succ_pos n) hn, ← minimumSq_change hg (Nat.succ_pos n) hm,
    hh.minimumSq (hg.change hm)] at h
  rw [GramShortest.normSq_first, he]
  exact h

/-- The final exact search either certifies the current head or installs
a shortest column. LLL preserves its minimality by hypothesis, and the
last suffix reduction preserves the leading squared length. -/
theorem finish_spec (hp : Preserves) {red : QMat (n+2) → Kannan.Step (n+2)}
    (hr : Correct red) {G : QMat (n+3)} (hg : Valid G)
    {x : Kannan.Step (n+3)} (hx : IsUnit x.matrix) (hxf : x.finished = true)
    (ht : Tail (change G x.matrix)) :
    let y := Kannan.finish red G x
    y.finished = true ∧ IsUnit y.matrix ∧ Reduced (change G y.matrix) := by
  let H := change G x.matrix
  have hv : Valid H := hg.change hx
  simp only [Kannan.finish, FastMatrix.tabulate_eq]
  split
  · rename_i he
    exact ⟨hxf, hx, ht.reduced_of_head
      ((GramShortest.search_eq_first_iff hv (Nat.succ_pos _)).mp he)⟩
  · let M := x.matrix * ExactReduction.firstMatrix H
    let L := RationalLLL.lll (change G M)
    let y := Kannan.save (M * L) x.finished
    have hm : IsUnit M := hx.mul (ExactReduction.first_unit H)
    have hy : IsUnit y.matrix := by
      rw [show y = Kannan.save (M * L) x.finished from rfl, Kannan.save_matrix]
      exact hm.mul (RationalLLL.lll_isUnit _)
    have hh : Head (change G M) := by
      rw [show M = x.matrix * ExactReduction.firstMatrix H from rfl, change_mul]
      exact firstMatrix_head hv
    have hyh : Head (change G y.matrix) := by
      rw [show y = Kannan.save (M * L) x.finished from rfl, Kannan.save_matrix, change_mul G M]
      exact hp _ (hg.change hm) hh
    obtain ⟨hf, hu, htail, heq⟩ := tailStep_spec hr hg hy hxf
    exact ⟨hf, hu, htail.reduced_of_head (head_transfer hg hy hu hyh heq)⟩

end DLog.ReductionSpec
