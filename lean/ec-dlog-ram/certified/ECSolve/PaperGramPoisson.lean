import ECSolve.PaperGram
import ThetaPoisson

/-! Iterated Poisson summation via real square completion, using the
one-dimensional Fourier theorem and the positive square root. -/
noncomputable section
namespace ECSolve.Gaussian.Gram
open BinaryEC.Duplication BinaryEC.ThetaPoisson
open scoped Real
variable {d : ℕ}
local notation "Pt" => BinaryEC.Duplication.Lattice d

def decay (x : ℝ) : ℂ := Real.exp (-π*x)

theorem decay_add (x y : ℝ) : decay (x+y) = decay x * decay y := by
  simp [decay,mul_add,Real.exp_add]

theorem decay_norm (x : ℝ) : ‖decay x‖ = Real.exp (-π*x) := by
  rw [decay,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem gaussian_real (p a b : ℝ) (x : ℤ) :
    gaussian (Complex.I*p) a b x =
      decay (p * ((x:ℝ)-a)^2) * wave (b*((x:ℝ)-a)) := by
  unfold gaussian E decay wave
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (π:ℂ) * p * ((x:ℂ)-a)^2 * Complex.I_sq

theorem mode_real {p : ℝ} (hp : 0 < p) (a b : ℝ) (y : ℤ) :
    mode (Complex.I*p) a b y =
      decay (((y:ℝ)-b)^2 / p) * wave (-a*(y:ℝ)) := by
  unfold mode E decay wave
  rw [Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

theorem scalar {p : ℝ} (hp : 0 < p) (a b : ℝ) :
    (∑' x : ℤ, decay (p * ((x:ℝ)-a)^2) * wave (b*((x:ℝ)-a))) =
      (1 / (Real.sqrt p:ℂ)) *
      ∑' y : ℤ, decay (((y:ℝ)-b)^2 / p) * wave (-a*(y:ℝ)) := by
  have hr : (Real.sqrt p:ℂ) = root (Complex.I*p) := by
    apply root_unique
    · rw [← Complex.ofReal_pow,Real.sq_sqrt hp.le,← mul_assoc,neg_mul,
        Complex.I_mul_I,neg_neg,one_mul]
    · simpa using Real.sqrt_pos.mpr hp
  simp_rw [← gaussian_real,← mode_real hp,hr]
  exact one_dimensional (by simpa using hp) _ _

def primal (T : Period d) (a b : Vec d) (x : Pt) :=
  decay (sqdist T (embed x-a)) * wave (dot b (embed x-a))

def dual (T : Period d) (a b : Vec d) (x : Pt) :=
  decay (sqdist T (embed x-b)) * wave (dot (-a) (embed x))

def Transform (T S : Period d) (r : ℂ) :=
  ∀ a b, (∑' x, primal T a b x) = r * ∑' x, dual S a b x
end ECSolve.Gaussian.Gram
