import ECSolve.PaperGridPrime
import ECSolve.PaperWindowQuadratic

namespace ECSolve.ShortBox.Window
open ECIdentity.HalfGrid Finset Gaussian.Gram Damping

def scalePair (a : ℚ) (x : ℚ × ℚ) := (a*x.1,a*x.2)

theorem scalePair_eq (a : ℚ) (x : ℚ × ℚ) : toC (scalePair a x) = (a:ℂ)*toC x := by
  apply Complex.ext <;> simp [scalePair,toC]

def basisAtZero (l : ℕ) (v : ℕ → ℚ) (i : ℕ) :=
  ∏ j ∈ (range (l+1)).erase i, (v i-v j)⁻¹ * (-v j)

theorem basisAtZero_eq (l : ℕ) (v : ℕ → ℚ) (i : ℕ) :
    (basisAtZero l v i:ℂ) = coeff (range (l+1)) (fun j => (v j:ℂ)) 0 i := by
  simp [basisAtZero,ECIdentity.HalfGrid.coeff,Lagrange.basis,Polynomial.eval_prod,Lagrange.basisDivisor]

def outerFactor (l : ℕ) := basisAtZero l (fun i => 2+(i:ℚ)/(64*l))
def innerFactor (A l : ℕ) := basisAtZero l (fun i => 1/((A:ℚ)+i))

theorem outerFactor_eq (l i : ℕ) : (outerFactor l i:ℂ) = outerWeight l i := by
  rw [outerFactor,basisAtZero_eq]
  unfold outerWeight
  congr 1; funext j; simp [outerNode,offset]

theorem innerFactor_eq (A l i : ℕ) : (innerFactor A l i:ℂ) = omegaWeight A l i := by
  rw [innerFactor,basisAtZero_eq]
  unfold omegaWeight
  congr 1; funext j; simp [ECIdentity.HalfGrid.node]

variable {d : ℕ}

def combine (M : ℕ) (z : (Fin d → Bool) → ℚ × ℚ) :=
  scalePair ((-(1/(2*(M:ℚ))))^d) (∑ b,
    scalePair (∏ i, if b i then (-1:ℚ) else 1) (z b))

theorem combine_eq (M : ℕ) (z : (Fin d → Bool) → ℚ × ℚ) :
    toC (combine M z) = combineEndpoints M (fun b => toC (z b)) := by
  simp [combine,combineEndpoints,endpointSign,scalePair_eq,toC_sum,apply_ite]

def extrap (l₀ l₁ A : ℕ) (z : ℕ → ℕ → (Fin d → Bool) → ℚ × ℚ) :=
  ∑ j ∈ range (l₀+1), scalePair (outerFactor l₀ j)
    (∑ i ∈ range (l₁+1), scalePair (innerFactor A l₁ i) (combine (A+i) (z j i)))

theorem extrap_eq (l₀ l₁ A : ℕ) (z : ℕ → ℕ → (Fin d → Bool) → ℚ × ℚ) :
    toC (extrap l₀ l₁ A z) = doubleExtrapolate l₀ l₁ A
      (fun j i b => toC (z j i b)) := by
  simp only [extrap,toC_sum,scalePair_eq,outerFactor_eq,innerFactor_eq,combine_eq,
    doubleExtrapolate,outerExtrapolate,extrapolate]

abbrev Values (J : Fin d → ℕ) := Choices J → ℕ → ℕ → (Fin d → Bool) → ℚ × ℚ

def collect {J : Fin d → ℕ} (l₀ l₁ A : ℕ) (z : Values J) :=
  ∑ c, extrap l₀ l₁ A (z c)

theorem collect_eq {J : Fin d → ℕ} (l₀ l₁ A : ℕ) (z : Values J) :
    toC (collect l₀ l₁ A z) = assembled l₀ l₁ A (fun c j i b => toC (z c j i b)) := by
  simp only [collect,toC_sum,extrap_eq,assembled]
end ECSolve.ShortBox.Window
