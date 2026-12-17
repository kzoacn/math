import ECSolve.PaperSphereOuter
import ECSolve.PaperSphereParameters

namespace ECSolve.FineDigits.SphereCRT
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Newton.Formula Digits Signed Signed.Compress
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT
variable {A g m Y d a : ℕ}

def coeffBits (A m : ℕ) := WeightBounds.bits (cutoff A m) m * (cutoff A m+2)

theorem coeff_bits (A m : ℕ) : SphereOuter.maxCoeff (allLevel A m) ≤ 2^coeffBits A m := by
  apply Finset.sup_le
  intro i _
  cases m with
  | zero => exact Nat.one_le_pow _ _ (by decide)
  | succ m => exact (Selection.constructed_size A m).2 i

def heightCap (A m g r : ℕ) := r * RAM.liftBits A m (2*g)
def precBits (A m g r p : ℕ) := (p+1)*(heightCap A m g r+1)
def bits (n a A m D g r p : ℕ) :=
  2*(rad A m (Signed.radius A m D)+1)*((2*(2*g)+1)*m) +
    (coeffBits A m * (2*g) + (n*a + (r+precBits A m g r p)*exponentLimit n a A m D g))

variable (B : Presentation) (w : Word Y d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (A R a D : ℕ)

theorem height_bound (z : Fin m → ℕ) :
    height B (Free.mass (allLevel A m) (2*g) z) ≤ heightCap A m g B.degree :=
  Nat.mul_le_mul_left _ ((RAM.valuation_bound B _ (Free.mass_pos _ _)).trans (RAM.mass_bits z))

theorem prec_bits (z : Fin m → ℕ) :
    precision B (Free.mass (allLevel A m) (2*g) z) ≤ 2^precBits A m g B.degree B.p.log2 := by
  rw [precision,precBits,pow_mul]
  exact (Nat.pow_le_pow_left Nat.lt_log2_self.le _).trans
    (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add_right (height_bound B A z) _))

theorem size_bits :
    Nat.clog 2 (SphereOuter.size B w j r L (allLevel A m) R a D) ≤
      bits (Sphere.alphabet R a) a A m D g B.degree B.p.log2 := by
  apply Nat.clog_le_of_le_pow
  unfold SphereOuter.size bits
  rw [RAM.parameters_eq B _ (Free.mass_pos _ _)]
  dsimp only
  rw [pow_add,pow_add,pow_add,pow_mul 2 _ ((2*(2*g)+1)*m),pow_mul 2 (coeffBits A m),pow_mul 2 (Sphere.alphabet R a),pow_mul 2 (B.degree+_),pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    (Nat.mul_le_mul (Nat.pow_le_pow_left (coeff_bits ..) _)
      (Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
        (Nat.pow_le_pow_left (Nat.mul_le_mul Nat.lt_two_pow_self.le (prec_bits B A _)) _)))

end ECSolve.FineDigits.SphereCRT
