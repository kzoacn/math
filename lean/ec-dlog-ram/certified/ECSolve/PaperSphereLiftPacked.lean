import ECSolve.PaperSphereLiftLevels
import ECSolve.PaperSphereVector

namespace ECSolve.ShortBox.Teich.RAM
open FineDigits ECIdentity Primary Lifted Grid Newton.Formula Digits Signed
variable {g Y d a d₀ n : ℕ}
    (B : Presentation) (w : Digits.Word Y d) (R lo hi J M D : ℕ)
    (η : Fin (d₀+1) → B.K) (A : ℕ)
    (l : (m : ℕ) → Level A m) (tables : SphereOuter.Data w a g d₀)

def collectPacked (ε : Degree.Signs a) :=
  gatherRows (a := a) B R M (Equiv.refl (Edge.Step w)) fun j =>
    gatherRows (a := a) B R M (choices (Edge.quotientCount w j.val) g) fun r =>
      part B w j r (Setup.layout (Edge.ordinaryCount w j.val) r)
        (l _) R lo hi J M D η (tables ε j r)

theorem collectPacked_eq (hl : l = allLevel A) :
    collectPacked B w R lo hi J M D η A l tables = collect B w R lo hi J M D η A tables := by
  subst l
  rfl

def packedBranchData (B : Presentation) (M A d₀ g : ℕ) (hb : 2 < n)
    (w : Digits.Word Y d) (v : Pullback.Forms n a) (t : ChartRows a B.K)
    (l : (m : ℕ) → Level A m) : SphereOuter.Data w a g d₀ :=
  branchData B M A d₀ g hb w v t (fun m => (l m).D)

theorem packedBranchData_eq (B : Presentation) (M A d₀ g : ℕ) (hb : 2 < n)
    (w : Digits.Word Y d) (v : Pullback.Forms n a) (t : ChartRows a B.K)
    (l : (m : ℕ) → Level A m) (hl : l = allLevel A) :
    packedBranchData B M A d₀ g hb w v t l =
      branchData B M A d₀ g hb w v t (fun m => (allLevel A m).D) := by
  subst l
  rfl

theorem cached_dim (j : Edge.Step w)
    (q : Fin (Edge.quotientCount w j.val) → Choice g) :
    Setup.dim (Edge.ordinaryCount w j.val) q ≤ 7*d := by
  have := Setup.dim_le (Edge.ordinaryCount w j.val) q
  have := (Edge.counts j.isLt).1
  have := (Edge.counts j.isLt).2.1
  omega

end ECSolve.ShortBox.Teich.RAM
