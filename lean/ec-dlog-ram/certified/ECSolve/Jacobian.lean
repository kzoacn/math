import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A three-variable Jacobian for the first net entries

The unknowns are the first multiplicative argument, the scale, and the
degeneration parameter. We clear the common theta denominators before
linearizing. The determinant has no numerical factor which must be inverted.
-/

noncomputable section
namespace ECSolve.Chart
open Matrix

variable {K : Type*} [Field K]

def choose (j : ℕ) := j*(j-1)/2

def initial (x : K) (j : ℕ) := x^choose j * (1-x^j) / (1-x)^(j^2)

def linear (x : K) (j : ℕ) (d : Fin 3 → K) :=
  (((j^2-1:ℕ):K) * d 1 * x^choose j + (choose j:K)*x^(choose j-1)*d 0) * (1-x^j)
  + x^choose j * (-((j:K)*x^(j-1)*d 0) + ((x^j)^2-(x^j)⁻¹)*d 2)
  - initial x j * (((j^2:ℕ):K)*(1-x)^(j^2-1)*(-d 0 + (x^2-x⁻¹)*d 2))

def jac (x : K) : Matrix (Fin 3) (Fin 3) K :=
  !![ x^2+4*x+1, 3*x*(x+1)*(1-x),
        (x+1)*(x^2-5*x+1)*(x^2+x+1)*(x-1)/x
    ; 3*x^2*(x+1)^3, 8*x^3*(1-x)*(x^2+x+1),
        (x-1)*(x^2+x+1)*(x^6-9*x^4-8*x^3-9*x^2+1)
    ; 2*x^5*(3*x^4+8*x^3+8*x^2+8*x+3), 15*x^6*(x+1)*(x^2+1)*(1-x),
        x^2*(x+1)*(x^2+1)*(x^2+x+1)*(x^6-x^5-15*x^3-x+1)*(x-1) ]

omit [Field K] in
private theorem thirdEntry (a b c : K) : ![a,b,c] (2 : Fin 3) = c := rfl

set_option maxHeartbeats 2500000 in
theorem jac_apply {x : K} (hx : x ≠ 0) (h₁ : 1-x ≠ 0) (d : Fin 3 → K) (i : Fin 3) :
    linear x (i.val+2) d = (jac x *ᵥ d) i := by
  simp only [mulVec,dotProduct, Fin.sum_univ_three]
  fin_cases i <;> norm_num [linear,initial,choose,jac,thirdEntry] <;> field_simp <;> ring

set_option maxHeartbeats 3000000 in
theorem jac_det {x : K} (hx : x ≠ 0) :
    (jac x).det = x^5*(x+1)^3*(x^2+x+1)*(1-x)^12 := by
  rw [det_fin_three]
  simp [jac]
  field_simp
  ring

structure Seed (x : K) : Prop where
  live : x ≠ 0
  unit : 1-x ≠ 0
  second : x+1 ≠ 0
  third : x^2+x+1 ≠ 0

theorem Seed.surj {x : K} (h : Seed x) : Function.Surjective (jac x).mulVec := by
  rw [mulVec_surjective_iff_isUnit,isUnit_iff_isUnit_det,jac_det h.live,isUnit_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.live)
    (pow_ne_zero _ h.second)) h.third) (pow_ne_zero _ h.unit)

end ECSolve.Chart
