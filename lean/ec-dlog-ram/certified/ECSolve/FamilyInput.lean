import ECSolve.FamilyRows
import ECSolve.JetInput

/-!
# Supplying the finite path input

The three common coefficient lists and each abscissa list have length
two. They are identical on every branch. A branch selection only changes
the multiplicative seeds away from the anchor.
-/

namespace ECSolve.Family

open Chart ECIdentity.NodalDet

variable {ι K : Type*} [Field K]

def input (o : ι) (a r s : K) (x z : ι → K) : Jet.Input ι K where
  a := lineList (a₀ (z o)) a
  r := lineList (r₀ (z o)) r
  s := lineList (s₀ (z o)) s
  ξ i := lineList (nodalX (z i) - nodalX (z o)) (x i)

def signs [DecidableEq ι] (o : ι) (z : ι → K) (ε : ι → Bool) (i : ι) : K :=
  if i = o then z i else if ε i then z i else (z i)⁻¹

theorem input_length (o : ι) (a r s : K) (x z : ι → K) :
    let A := input o a r s x z
    A.a.length = 2 ∧ A.r.length = 2 ∧ A.s.length = 2 ∧ ∀ i, (A.ξ i).length = 2 :=
  ⟨rfl,rfl,rfl,fun _ => rfl⟩

namespace Data

variable [LinearOrder ι] (D : Data ι K)

theorem input_rep (ε : ι → Bool) (k : ℕ) :
    (input D.o D.F.a D.F.r D.F.s D.x D.z).Rep (D.path ε) k :=
  ⟨lineList_cut _ _ _,lineList_cut _ _ _,lineList_cut _ _ _,fun _ => lineList_cut _ _ _⟩

theorem signs_eq (ε : ι → Bool) : signs D.o D.z ε = D.branch ε := rfl

theorem signs_seeds (ε : ι → Bool) : Seeds (signs D.o D.z ε) D.o := D.seed ε

end Data
end ECSolve.Family
