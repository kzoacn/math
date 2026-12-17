import ECSolve.HKZHeight

/-!
# Length control independent of the input coordinates

In any unimodular basis a short generating family has a nonzero
coefficient in each position. Projection onto the tail preserves
this property for the corresponding positions. Applied to each suffix,
the first-vector guarantee bounds all Gram–Schmidt lengths of an LLL
output, even when its input was a very large change of the original basis.

The suffix transport argument is adapted from the MIT-licensed
`projected_tail` in DLog/HKZConfirmation.lean of the upstream tree
identified in DLog/License.lean.
-/

namespace ECSolve.HKZ

open Matrix
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Realization (ZMat castMat)
open DLog.GramMatrix (Valid change)
open DLog.Triangular (Mat Positive back)
open DLog.Segment (ProjectedShortest)
open DLog.GramShortest (normSq first)
open DLog.ReductionSpec (Reduced Tail change_mul change_one normSq_change)
open DLog.RationalLLL (sweep sizeReduce readTable coefficients lll)
open DLog.HKZ (tailBlock tailBlock_positive)

variable {n b h : ℕ}

/-- Every coordinate occurs in some short vector. -/
def ShortGenerators (G : QMat n) (h : ℕ) : Prop :=
  ∀ i, ∃ z : Fin n → ℤ, z i ≠ 0 ∧ normSq G z ≤ (2:ℚ)^h

/-- Squared lengths after orthogonal projection onto each successive suffix. -/
def OrthDiag (R : Mat n) (h : ℕ) : Prop :=
  ∀ i, R i i ^ 2 ≤ (2:ℝ)^h

theorem Diag.generators {G : QMat n} (hh : Diag G h) {U : ZMat n} (hu : IsUnit U) :
    ShortGenerators (change G U) h := by
  obtain ⟨V, hv⟩ := hu.exists_right_inv
  have hv' : V * U = 1 := mul_eq_one_comm.mp hv
  intro i
  obtain ⟨j, hj⟩ : ∃ j, V i j ≠ 0 := by
    by_contra! he
    have h := congrArg (fun M : ZMat n => M i i) hv'
    simp [Matrix.mul_apply, he] at h
  refine ⟨V.col j, hj, ?_⟩
  have he : U *ᵥ V.col j = (1 : ZMat n).col j := by
    change (U * V).col j = _
    rw [hv]
  rw [normSq_change, he]
  simpa [normSq, dotProduct, mulVec, Matrix.one_apply] using hh j

theorem lll_project_eq (G : QMat (n+1)) :
    DLog.RationalLLL.project G (coefficients G) = DLog.Kannan.project G := by
  ext i j
  simp [DLog.RationalLLL.project, coefficients, DLog.Kannan.project, mul_div_assoc]

theorem ShortGenerators.project {G : QMat (n+1)} (hh : ShortGenerators G h) (hg : Valid G) :
    ShortGenerators (DLog.Kannan.project G) h := by
  intro i
  obtain ⟨z, hz, hb⟩ := hh i.succ
  rw [← lll_project_eq]
  exact ⟨z ∘ Fin.succ, hz, (DLog.RationalLLL.projection_le hg z).2.trans hb⟩

private theorem suffix_entry {k m : ℕ} (e : n = k+m) (R : Mat n) (i j : Fin m) :
    back k m (e ▸ R) i j = R ((Fin.natAdd k i).cast e.symm) ((Fin.natAdd k j).cast e.symm) := by
  subst n
  rfl

private theorem shortest_tail {R : Mat (n+1)} (hk : ProjectedShortest R) :
    ProjectedShortest (tailBlock R) := by
  intro k d e i hi
  subst n
  let h : k+d+1 = k+1+d := by omega
  have he : back (k+1) d (h ▸ R) = back k d (tailBlock R) := by
    ext j l
    rw [suffix_entry, back, tailBlock, submatrix_apply, submatrix_apply]
    congr 1 <;> apply Fin.ext <;> simp <;> omega
  have hh := hk (k+1) d h i hi
  dsimp only at hh ⊢
  rwa [he] at hh

theorem ShortGenerators.hkz {G : QMat n} (hh : ShortGenerators G h) (hg : Valid G)
    {R : Mat n} (hr : Positive R) (he : castMatrix G = Rᵀ * R)
    (hk : ProjectedShortest R) : OrthDiag R h := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero =>
      obtain ⟨z, hz, hb⟩ := hh 0
      have hne : z ≠ 0 := fun h => hz (congrFun h 0)
      have hm := DLog.ReductionSpec.projected_first hk z hne
      have hb' : (normSq G z : ℝ) ≤ (2:ℝ)^h := by exact_mod_cast hb
      rw [DLog.GramShortest.normSq_cast he, DLog.SplitGeometry.squared, dotProduct] at hb'
      simpa only [sq] using hm.trans (by simpa only [sq] using hb')
    | succ i =>
      exact ih (hh.project hg) (DLog.ReductionSpec.project_valid hg) (tailBlock_positive hr)
        (DLog.ExactReduction.project_gram hr he) (shortest_tail hk) i

theorem ShortGenerators.terminal {G : QMat n} (hh : ShortGenerators G h) (hg : Valid G)
    {R : Mat n} (hr : Positive R) (he : castMatrix G = Rᵀ * R)
    (ht : (sweep (3/4) G).violation = none) : OrthDiag R (n+h) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero =>
      obtain ⟨z, hz, hb⟩ := hh 0
      have hne : z ≠ 0 := fun h => hz (congrFun h 0)
      have hm := (DLog.RationalLLL.terminal_first_le hg ht z hne).trans
        (mul_le_mul_of_nonneg_left hb (by positivity))
      rw [DLog.GramShortest.normSq_first, ← pow_add] at hm
      rw [← DLog.QuasiNodes.gram_zero hr he]
      exact (show (G 0 0:ℝ) ≤ 2^(n+1-1+h) by exact_mod_cast hm).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    | succ i =>
      have hr' : (sweep (3/4) (DLog.Kannan.project G)).violation = none := by
        cases n with
        | zero => exact Fin.elim0 i
        | succ n =>
          rw [← lll_project_eq]
          exact (DLog.RationalLLL.terminal_pair hg ht).2
      have hi := ih (hh.project hg) (DLog.ReductionSpec.project_valid hg) (tailBlock_positive hr)
        (DLog.ExactReduction.project_gram hr he) hr' i
      exact hi.trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem orthDiag_input {G : QMat n} (hh : Diag G h)
    {R : Mat n} (he : castMatrix G = Rᵀ * R) : OrthDiag R h := by
  intro i
  have hb : (G i i : ℝ) ≤ (2:ℝ)^h := by exact_mod_cast hh i
  change castMatrix G i i ≤ _ at hb
  rw [he, Matrix.mul_apply] at hb
  simp only [transpose_apply, ← sq] at hb
  exact (Finset.single_le_sum (f := fun j => R j i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hb

theorem OrthDiag.sized {G : QMat n} {R : Mat n} (hh : OrthDiag R h)
    (hr : Positive R) (he : castMatrix G = Rᵀ * R)
    (hs : DLog.SizeReduction.SizeReduced R) : Diag G (n+h) := by
  intro j
  have hb (i : Fin n) : R i j ^ 2 ≤ (2:ℝ)^h := by
    have hle : |R i j| ≤ R i i := by
      rcases lt_trichotomy i j with h | h | h
      · exact (hs h).trans (half_le_self (hr.diag i).le)
      · rw [h, abs_of_pos (hr.diag j)]
      · rw [hr.upper h, abs_zero]
        exact (hr.diag i).le
    have hu := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs] at hu
    exact hu.trans (hh i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hG : (G j j : ℝ) ≤ (2:ℝ)^(n+h) := by
    change castMatrix G j j ≤ _
    rw [he, Matrix.mul_apply]
    simp only [transpose_apply, ← sq]
    exact hsum.trans ((BinaryEC.ThetaBox.Fits.nat n).mul (BinaryEC.ThetaBox.Fits.pow_two h)).2
  exact_mod_cast hG

theorem OrthDiag.shear {G : QMat n} {R : Mat n} (hh : OrthDiag R h)
    (hr : Positive R) (he : castMatrix G = Rᵀ * R) :
    Diag (change G (sizeReduce G)) (n+h) := by
  obtain ⟨hb, hd, hs, _⟩ := DLog.RationalLLL.sizeReduce_spec hr he
  have h' : OrthDiag (R * castMat (sizeReduce G)) h := by
    intro i
    rw [hd]
    exact hh i
  apply h'.sized hb _ hs
  rw [DLog.GramMatrix.cast_change, he, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem Diag.reduced {G : QMat n} (hh : Diag G h) {U : ZMat n} (hu : IsUnit U)
    (hr : Reduced (change G U)) : Diag (change G U) (n+h) := by
  have hg := hr.valid
  obtain ⟨R, hp, he, hk, hs⟩ := hr
  exact ((hh.generators hu).hkz hg hp he hk).sized hp he hs

theorem ShortGenerators.tail {G : QMat (n+1)} (hh : ShortGenerators G h)
    (hr : Tail G) (ha : G 0 0 ≤ (2:ℚ)^h) : Diag G (n+1+h) := by
  have hg := hr.valid
  obtain ⟨R, hp, he, hk, hs⟩ := hr
  have htail := (hh.project hg).hkz (DLog.ReductionSpec.project_valid hg)
    (tailBlock_positive hp) (DLog.ExactReduction.project_gram hp he) hk
  have hdiag : OrthDiag R h := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [← DLog.QuasiNodes.gram_zero hp he]
      exact_mod_cast ha
    | succ i => exact htail i
  exact hdiag.sized hp he hs

/-- The pass compares against a threshold only after forming each local
correction. Its column table is independent of the comparison threshold. -/
theorem sweep_cols_eq (δ : ℚ) (G : QMat n) : readTable (sweep δ G).cols = sizeReduce G := by
  rw [sizeReduce, DLog.FastMatrix.tabulate_eq]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sweep, ih]

theorem Diag.lll_after {G : QMat n} (hh : Diag G h) (hg : Valid G)
    {U : ZMat n} (hu : IsUnit U) : Diag (change G (U * lll (change G U))) (n+(n+h)) := by
  obtain ⟨N, hn, ht, hout, _⟩ := DLog.RationalLLL.lll_terminal (hg.change hu)
  rw [hout, ← Matrix.mul_assoc, ← change_mul, sweep_cols_eq]
  rw [← change_mul] at ht
  have hg' := hg.change (hu.mul hn)
  obtain ⟨R, hr, he⟩ := gram_triangular hg'
  rw [change_mul G (U*N)]
  exact ((hh.generators (hu.mul hn)).terminal hg' hr he ht).shear hr he

theorem Diag.lll {G : QMat n} (hh : Diag G h) (hg : Valid G) :
    Diag (change G (DLog.RationalLLL.lll G)) (n+(n+h)) := by
  simpa only [change_one, Matrix.one_mul] using hh.lll_after hg (U := 1) isUnit_one

end ECSolve.HKZ
