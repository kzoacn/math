import ECSolve.PaperLLLBasis
import ECSolve.HKZLLL

/-! Supply an integral reduced basis for every positive rational form.
The reduced cover counter is bounded in terms of the cleared Gram
encoding width. LLL passes and list visits are measured separately. -/
namespace ECSolve.Gaussian.Gram.RatForm.LLL
open BinaryEC.Duplication Matrix Finset
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.GramShortest (normSq)
open DLog.RationalLLL (lll lll_isUnit)
open ECSolve.TraceCRT.BinaryPT
variable {r : ℕ}

theorem cube_bound {G : QMat r} (hg : Valid G) {b : ℕ} (hd : HKZ.Diag G b)
    (x : ShortBox.Vec r) (hx : ∀ i, |x i| ≤ 1) :
    normSq G x ≤ 2^(r+r+b) := by
  have hu (i : Fin r) : |(x i:ℚ)| ≤ 1 := by exact_mod_cast hx i
  simp only [normSq,dotProduct,mulVec,mul_sum]
  refine le_trans (b := ∑ _ : Fin r, ∑ _ : Fin r, (2:ℚ)^b) ?_ ?_
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (by positivity) (hu i)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) (hu j)).trans (hd.entries hg i j))
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_assoc,pow_add]
    have hh : (r:ℚ) ≤ 2^r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
    exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hh) (by positivity)

def bits (A : M r) := (encode (gram A)).width
def cubeHeight (A : M r) := r+r+(r+(r+bits A))

theorem basis_cube (A : M r) (ht : PositiveImag (period A)) :
    (basis A).g.Cube (cubeHeight A) := by
  have he : safe A = A := by simp [safe,(positive_iff A).mpr ht]
  have hg := gram_valid A ht
  have hd := (HKZ.height_of_width hg).diag.lll hg
  intro x hx
  have hu := cube_bound (hg.change (lll_isUnit _)) hd (x ∘ Fin.rev) (fun i => hx i.rev)
  rw [DLog.ReductionSpec.normSq_change,norm_eq,← form_eq] at hu
  have heq : (basis A).g.q x = form (conjugate A (lll (gram A))) x x := by
    change form (conjugate (safe A) (lll (gram (safe A)))) x x = _
    rw [he]
  rw [heq]
  exact_mod_cast hu

def cvp : CVP r := fast basis

theorem cvp_correct : CorrectCVP (cvp (r := r)) := fast_correct basis basis_spec

def solve (X : Data r) (m : ℕ) := evaluateWith cvp X m

theorem solve_error (X : Data r) (m : ℕ) (ht : PositiveImag X.view.τ)
    (hs : ∀ i j, X.C i j = X.C j i) :
    ‖toC (solve X m) - X.view.value‖ ≤ 1/(2:ℝ)^m :=
  evaluateWith_error cvp_correct X m ht hs

theorem passes (A : M r) (ht : PositiveImag (period A)) :
    DLog.RationalLLL.fuel (gram A) ≤ HKZ.fuelBound r (bits A) :=
  HKZ.fuel_le (gram_valid A ht)

theorem prep_work (A : M r) (ht : PositiveImag (period A)) :
    (basis A).g.prepare.2 ≤ 12*(1+(cubeHeight A+r+2))*24^r :=
  (basis A).g.prep_cube_work (basis_cube A ht)

theorem target_work (A : M r) (a : V r) (ht : PositiveImag (period A)) :
    ((basis A).cacheSolve A a).2 ≤
      2*(1+((basis A).coeffBits A a + (bound A+cubeHeight A)))*6^r :=
  (basis A).cache_work A a ht (basis_spec A ht).1 (basis_cube A ht)

theorem measured_spec (A : M r) (a : V r) (ht : PositiveImag (period A)) :
    ((basis A).measured A a).1 = cvp A a ∧
    ((basis A).measured A a).2 ≤
      12*(1+(cubeHeight A+r+2))*24^r +
      2*(1+((basis A).coeffBits A a + (bound A+cubeHeight A)))*6^r :=
  ⟨rfl,Nat.add_le_add (prep_work A ht) (target_work A a ht)⟩

theorem packed_lll {I : Type} {X : I → Tree} {d : I → ℕ} (A : ∀ i, M (d i))
    (hr : P X d) (hs : Small X d) (hG : P X (fun i => gram (A i)))
    (ht : ∀ i, PositiveImag (period (A i))) :
    P X (fun i => lll (gram (A i))) :=
  HKZ.Program.lll hr hs hG (fun i => gram_valid (A i) (ht i))

end ECSolve.Gaussian.Gram.RatForm.LLL
