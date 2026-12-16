import ECSolve.Height
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Two branches for each ordinate

The first component records values at the destination. Each other
component lives over the same formal parameter. Branch separation is
required only on the initial fibre.
-/

noncomputable section
namespace ECSolve.Project
open PowerSeries

abbrev Ring (ι K : Type*) := K × ((ι → Bool) → PowerSeries K)

variable {ι K : Type*} [Field K] (y₀ : ι → K) (Y : ι → Bool → K⟦X⟧)

def vars : Height.Vars ι K (Ring ι K) where
  C := (RingHom.id K).prod (Pi.ringHom fun _ => C)
  t := (1, fun _ => X)
  y i := (y₀ i, fun ε => Y i (ε i))

structure Valid (L N : ι → Polynomial K) : Prop where
  unit (i : ι) : IsUnit (Y i true - Y i false)
  degL (i : ι) : (L i).natDegree ≤ 2
  degN (i : ι) : (N i).natDegree ≤ 4
  base (i : ι) : y₀ i ^ 2 + (L i).eval 1 * y₀ i = (N i).eval 1
  branch (i : ι) (b : Bool) :
    Y i b ^ 2 + (L i : K⟦X⟧) * Y i b = (N i : K⟦X⟧)

/-- The two linear Lagrange basis values share a denominator. -/
def basis (i : ι) (b : Bool) : K⟦X⟧ :=
  (if b then C (y₀ i) - Y i false else Y i true - C (y₀ i)) *
    (Y i true - Y i false)⁻¹

def weight [Fintype ι] (ε : ι → Bool) : K⟦X⟧ :=
  ∏ i, basis y₀ Y i (ε i)

end ECSolve.Project
