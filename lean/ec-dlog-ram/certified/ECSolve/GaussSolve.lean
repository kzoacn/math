import ECSolve.GaussCell
import ECSolve.GaussHKZ

/-!
# A deterministic, finite solver for box sums with rational phase

For every positive modulus, this executable definition returns two
signed integers at binary scale b+2. Its absolute complex error is at
most 2⁻ᵇ. The calculation includes the Kannan reductions, the closed
ellipsoid searches, the tensor Taylor integrals and the approximated
exterior coefficients.
-/

namespace ECSolve.Gauss
open ECSolve.Scalar BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson
open BinaryEC.Smoothing (Plan Indices depth spacing rectangles)

variable {d p B : ℕ} {J : Job d} {R : Measured}

namespace Job

abbrev Bases (J : Job d) := ∀ c : J.Plans, J.Final c

noncomputable def factors (J : Job d) (R : Measured) : Factors J.P J.b :=
  fun c v y => decode (J.P+1) (J.coeff (J.trace R c).1 c v.1 y)

variable {D : J.Bases} {u : ∀ c, Run (D c)}

noncomputable def raw {h : J.Valid p B} (hm : ∀ c, Matches h R (u c)) :
    RawCells J.a (lift J.l) u := fun c v => (hm c).raw v

noncomputable def data {h : J.Valid p B} (hm : ∀ c, Matches h R (u c)) :=
  RawCells.checked (raw hm) h.symm h.pos h.linear h.budget

theorem accurate {h : J.Valid p B} (hm : ∀ c, Matches h R (u c)) :
    (data hm).Accurate :=
  RawCells.automatic (raw hm) h.symm h.pos h.sides h.linear h.budget

theorem factors_valid {h : J.Valid p B} (hm : ∀ c, Matches h R (u c)) :
    (data hm).ValidFactors J.off (J.factors R) :=
  fun c v y _ => (hm c).coefficient v.1 y

theorem numerator_eq {h : J.Valid p B} (hm : ∀ c, Matches h R (u c)) :
    (J.run R).1.1 = (data hm).numerator (J.factors R) := by
  rw [run_eq,Data.numerator]
  simp only [block,Prod.fst_sum,tiles_eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_attach (rectangles J.P c)
    (fun v => (J.tile (J.trace R c).1 c v).1)]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [tile,Cq.term_eq J.P]
  rfl

theorem result (h : J.Valid p B) (hR : Correct R) :
    ‖(∑ y ∈ Smoothing.box J.a J.b, character J.A J.m (lift J.l) J.off y) -
        decode J.P (J.run R).1.1‖ < (2:ℝ)^(-(p:ℝ)-3) ∧
      ‖GaussianInt.toComplex (J.run R).1.1‖ ≤ (2:ℝ)^(2*J.P+3) := by
  choose D u hm using h.matches hR
  rw [numerator_eq hm]
  have hf := factors_valid hm
  exact ⟨Data.full_error (accurate hm) h.budget h.pos h.sides hf,
    ((data hm).numerator_norm _).trans (Data.totalNorm_bound h.budget h.pos h.sides hf)⟩

end Job

theorem output_zero (b q : ℕ) : output b q 0 = (0,0) := by
  simp [output,encodeInt]

theorem solveWith_valid (hR : Correct R) : Valid (solveWith R) := by
  intro d P b hm
  change P.Accurate b (output b (working P b) (measured R P b).1.1)
  by_cases hp : ∀ i, 0 < P.len i
  · have hv := job_valid P b hm hp
    rw [measured,if_pos hp]
    apply output_accurate
    rw [box_eq]
    exact (Job.result hv hR).1
  · rw [measured,if_neg hp]
    change P.Accurate b (output b (working P b) 0)
    rw [output_zero]
    exact empty P hp b

/-- Signed dyadic output at scale b+2. -/
def solve : Solver := solveWith HKZ.run

theorem valid : Valid solve := solveWith_valid hkz_correct

theorem error (P : Phase d) (b : ℕ) (hm : 0 < P.m) :
    ‖dyadic (b+2) (solve P b) - P.total‖ ≤ 1 / 2^b :=
  valid P b hm

#print axioms valid
#print axioms error

end ECSolve.Gauss
