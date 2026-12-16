import ECSolve.PaperLLLGram

/-! The exact LLL change of basis with materialized integral Gram
entries and reversed lattice coordinates. -/
namespace ECSolve.Gaussian.Gram.RatForm.LLL
open BinaryEC.Duplication Matrix Finset
open DLog.Realization (ZMat)
open DLog.GramShortest (normSq)
open DLog.RationalLLL (lll lll_isUnit)
open DLog.FastMatrix (tabulate tabulate_eq)
open ECSolve.Voronoi (Metric)
variable {r : ℕ}
local notation "Pt" => ShortBox.Vec r

def inverse (P : ZMat r) : ZMat r :=
  (DLog.FastMatrix.inverse (P.map (Int.castRingHom ℚ))).map Rat.num

theorem inverse_eq (P : ZMat r) (hp : IsUnit P) : inverse P = ↑(hp.unit⁻¹) := by
  have he : (↑(hp.unit⁻¹):ZMat r) * P = 1 := hp.unit.inv_val
  have hq : ((↑(hp.unit⁻¹):ZMat r).map (Int.castRingHom ℚ)) *
      P.map (Int.castRingHom ℚ) = 1 := by
    rw [← Matrix.map_mul,he,Matrix.map_one _ (map_zero _) (map_one _)]
  rw [inverse,DLog.FastMatrix.inverse_eq,Matrix.inv_eq_left_inv hq]
  ext i j
  simp

def reindex (P : ZMat r) (hp : IsUnit P) : Pt ≃+ Pt where
  toFun x := P *ᵥ (x ∘ Fin.rev)
  invFun y := (inverse P *ᵥ y) ∘ Fin.rev
  left_inv x := by
    dsimp only
    rw [inverse_eq _ hp,mulVec_mulVec,show (↑(hp.unit⁻¹):ZMat r) * P = 1 from hp.unit.inv_val,
      one_mulVec]
    funext i; simp
  right_inv y := by
    simp only [Function.comp_def,Fin.rev_rev]
    rw [inverse_eq _ hp,mulVec_mulVec,show P * (↑(hp.unit⁻¹):ZMat r) = 1 from hp.unit.val_inv,
      one_mulVec]
  map_add' x y := (mulVec_add P (x ∘ Fin.rev) (y ∘ Fin.rev))

def conjugate (A : M r) (P : ZMat r) : ZMat r :=
  tabulate (tabulate (Pᵀ * tabulate (integral A)) * P)

theorem conjugate_symm (A : M r) (P : ZMat r) : (conjugate A P)ᵀ = conjugate A P := by
  simp only [conjugate,tabulate_eq,transpose_mul,integral_symm,transpose_transpose,Matrix.mul_assoc]

def form (Z : ZMat r) (x y : Pt) := (x ∘ Fin.rev) ⬝ᵥ Z *ᵥ (y ∘ Fin.rev)

theorem form_eq (A : M r) (P : ZMat r) (x : Pt) :
    form (conjugate A P) x x = (P *ᵥ (x ∘ Fin.rev)) ⬝ᵥ
      (integral A) *ᵥ (P *ᵥ (x ∘ Fin.rev)) := by
  simp only [form,conjugate,tabulate_eq,← mulVec_mulVec]
  rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose]

theorem norm_eq (A : M r) (x : Pt) :
    normSq (gram A) x = ((x ⬝ᵥ integral A *ᵥ x:ℤ):ℚ) := by
  simp [normSq,gram,dotProduct,mulVec]

theorem real_eq (A : M r) (x : Pt) :
    ((x ⬝ᵥ integral A *ᵥ x:ℤ):ℝ) = (↑(2 * common A:ℕ):ℝ) * sqdist (period A) (embed x) := by
  rw [← gram_sq]
  simp [embed,dotProduct,mulVec,DLog.RationalGeometry.castMatrix,gram]

def metric (A : M r) (h : PositiveImag (period A)) (P : ZMat r) (hp : IsUnit P) :
    Metric r :=
  let Z := conjugate A P
  { B := {
      toFun x := {
        toFun := form Z x
        map_zero' := by
          change (x ∘ Fin.rev) ⬝ᵥ Z *ᵥ (0 : Pt) = 0
          simp
        map_add' y z := by
          change _ ⬝ᵥ Z *ᵥ ((y ∘ Fin.rev)+(z ∘ Fin.rev)) = _
          rw [mulVec_add,dotProduct_add]
          rfl }
      map_zero' := by ext y; simp [form,Function.comp_def]
      map_add' x y := by
        ext z
        exact add_dotProduct (x ∘ Fin.rev) (y ∘ Fin.rev) _ }
    symm x y := by
      change form (conjugate A P) x y = form (conjugate A P) y x
      unfold form
      rw [dotProduct_mulVec,← mulVec_transpose,conjugate_symm,dotProduct_comm]
    pos x hx := by
      change 0 < form (conjugate A P) x x
      rw [form_eq,← Int.cast_pos (R := ℚ),← norm_eq]
      apply DLog.GramShortest.normSq_pos (gram_valid A h)
      exact fun he => hx ((reindex P hp).injective (he.trans (map_zero (reindex P hp)).symm)) }

def fromPositive (A : M r) (h : PositiveImag (period A)) : Basis r :=
  let P := lll (gram A)
  let hp := lll_isUnit (gram A)
  ⟨metric A h P hp,reindex P hp,2 * common A⟩

theorem matches_pos (A : M r) (h : PositiveImag (period A)) : (fromPositive A h).Matches A := by
  refine ⟨Nat.mul_pos (by decide) (common_pos _),fun x => ?_⟩
  change (form (conjugate A (lll (gram A))) x x:ℝ) = _
  rw [form_eq,real_eq]
  rfl

theorem reduced_pos (A : M r) (h : PositiveImag (period A)) : (fromPositive A h).g.Reduced := by
  apply Voronoi.LLL.lll_reduced (gram_valid A h)
  intro x
  change _ = (form (conjugate A (lll (gram A))) x x:ℚ)
  rw [form_eq,norm_eq]

def basis (A : M r) := fromPositive (safe A) (safe_positive A)

theorem basis_spec (A : M r) (h : PositiveImag (period A)) :
    (basis A).Matches A ∧ (basis A).g.Reduced := by
  have he : safe A = A := by simp [safe,(positive_iff A).mpr h]
  have hm : (basis A).Matches (safe A) := matches_pos (safe A) (safe_positive A)
  rw [he] at hm
  exact ⟨hm,reduced_pos (safe A) (safe_positive A)⟩

end ECSolve.Gaussian.Gram.RatForm.LLL
