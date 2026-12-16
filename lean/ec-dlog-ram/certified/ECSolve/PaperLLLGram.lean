import ECSolve.PaperLLLReduced
import Mathlib.Analysis.Matrix.Order

/-! Clear a rational quadratic form by a single positive integer.
Symmetrize before LLL, so only positivity of the quadratic form is
required. A recursive rational pivot test makes preprocessing total. -/
namespace ECSolve.Gaussian.Gram.RatForm.LLL
open BinaryEC.Duplication Matrix Finset
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid)
open scoped MatrixOrder
variable {r : ℕ}

def positive : {r : ℕ} → M r → Bool
  | 0,_ => true
  | _+1,A => decide (0 < pivotQ A) && positive (materialMatrix (schurQ A))

theorem positive_iff (A : M r) : positive A = true ↔ PositiveImag (period A) := by
  induction r with
  | zero =>
    exact iff_of_true rfl (fun x hx => (hx (Subsingleton.elim _ _)).elim)
  | succ r ih =>
    rw [positive,materialMatrix_eq,Bool.and_eq_true,decide_eq_true_eq,ih,← schur_eq]
    have hp : 0 < pivotQ A ↔ 0 < pivot (period A) := by simp [pivotQ,pivot,period]
    rw [hp]
    refine ⟨fun ⟨hh,hs⟩ x hx => ?_,fun h => ⟨pivot_pos h,schur_pos h⟩⟩
    rw [pivot_split _ hh]
    by_cases he : rest x = 0
    · have hn : x 0 ≠ 0 := fun h => nonzero_rest hx h he
      rw [he,show dot (coeff (period A)) 0 = 0 by simp [dot],add_zero]
      exact add_pos_of_pos_of_nonneg (mul_pos hh (sq_pos_of_ne_zero hn)) (hs.nonneg _)
    · exact add_pos_of_nonneg_of_pos (by positivity) (hs _ he)

def safe (A : M r) : M r :=
  if positive A then A else fun i j => if i = j then 1 else 0

theorem safe_positive (A : M r) : PositiveImag (period (safe A)) := by
  unfold safe
  split
  next h => exact (positive_iff A).mp h
  · convert identity_pos r using 1
    funext i j
    by_cases h : i = j <;> simp [period,identityForm,h]

def common (A : M r) := ∏ i, denom (A i)
theorem common_pos (A : M r) : 0 < common A := prod_pos fun _ _ => denom_pos _

def entry (A : M r) (i j : Fin r) := ⌊A i j * common A⌋

theorem entry_eq (A : M r) (i j : Fin r) :
    (entry A i j:ℝ) = (A i j:ℝ) * common A := by
  have hd : (A i j).den ∣ common A :=
    dvd_trans (dvd_prod_of_mem (fun k => (A i k).den) (mem_univ j))
      (dvd_prod_of_mem (fun k => denom (A k)) (mem_univ i))
  obtain ⟨n,h⟩ := hd
  unfold entry
  rw [h,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num,← Int.cast_natCast,
    ← Int.cast_mul,Int.floor_intCast]
  have he : ((A i j).num:ℝ) = (A i j:ℝ) * (A i j).den := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num (A i j)).symm
  push_cast
  rw [he,mul_assoc]

def integral (A : M r) : ZMat r := Matrix.of fun i j => entry A i j + entry A j i

def gram (A : M r) : QMat r := (integral A).map (Int.castRingHom ℚ)

theorem integral_symm (A : M r) : (integral A)ᵀ = integral A := by
  ext i j
  simp [integral,add_comm]

theorem cast_entry (A : M r) (i j : Fin r) :
    castMatrix (gram A) i j = ((A i j:ℝ) + A j i) * common A := by
  simp [gram,integral,castMatrix,entry_eq,add_mul]

theorem gram_sq (A : M r) (x : Vec r) :
    x ⬝ᵥ (castMatrix (gram A) *ᵥ x) =
      ((2*common A:ℕ):ℝ) * sqdist (period A) x := by
  simp only [dotProduct,mulVec,cast_entry,mul_sum,sqdist,period,
    Complex.mul_I_im,Complex.ratCast_re]
  rw [show ((2*common A:ℕ):ℝ) = (common A:ℝ) + common A by push_cast; ring]
  simp only [add_mul,sum_add_distrib]
  -- Both transposed copies give the same scalar.
  conv_lhs => simp only [mul_add,sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

theorem gram_valid (A : M r) (ht : PositiveImag (period A)) : Valid (gram A) := by
  let Q := castMatrix (gram A)
  have hd : Q.PosDef := by
    apply posDef_iff_dotProduct_mulVec.mpr
    constructor
    · rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
      ext i j
      simp [Q,cast_entry,add_comm]
    · intro x hx
      rw [show star x = x from star_trivial _,gram_sq]
      exact mul_pos (by have := common_pos A; positivity) (ht x hx)
  let F := CFC.sqrt Q
  have hf : Fᵀ = F := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg Q).posSemidef.isHermitian
  have he : Q = Fᵀ * F := by
    rw [hf]
    exact (CFC.sqrt_mul_sqrt_self Q hd.posSemidef.nonneg).symm
  refine ⟨F,?_,he⟩
  have hh := hd.det_pos
  rw [he,det_mul,det_transpose] at hh
  exact fun h => by rw [h,zero_mul] at hh; exact lt_irrefl _ hh

end ECSolve.Gaussian.Gram.RatForm.LLL
