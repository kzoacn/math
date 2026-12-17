import ECSolve.PaperSphereGridWindow

namespace ECSolve.FineDigits.SphereGrid
open ECIdentity Digits Primary ShortBox Lifted Grid Finset Windows Signed.Compress
open Newton.Formula (Coset)
open scoped Classical
variable {A m g Y d a k ℓ : ℕ} [Fact ℓ.Prime] (w : Word Y d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Signed.Choice g)
    (L : Signed.Layout (Signed.Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level A m) (σ : Fin (Edge.quotientCount w j.val) → Bool) (c : Coset m (2*g))
    (M D B lo hi J : ℕ) (o : Fin k ≃ SlotsFor a m g) (b : SlotsFor a m g → ZMod ℓ)

def compute : ZMod ℓ :=
  computeCore J B c (windows (g:=g) w j (m:=m) A M D)
    (Signed.Compress.forms w j r L σ c a A M) (Signed.Compress.phase (limit (Sphere.alphabet B a) A m D) o b)
    l b (Signed.radius A m D) lo hi

theorem compute_eq (hJ : J ≤ Sphere.radius B a) :
    compute w j r L l σ c M D B lo hi J o b =
      sumOver w j r L l (Sphere.shell B a lo hi J) σ c M D b :=
  computeCore_eq J B c (windows (g:=g) w j (m:=m) A M D) (Signed.Compress.forms w j r L σ c a A M)
    (Signed.Compress.phase (limit (Sphere.alphabet B a) A m D) o b) l b
    (Signed.Compress.read w j r L σ c A M) (exponents (limit (Sphere.alphabet B a) A m D))
    (V:=Signed.radius A m D) (lo:=lo) (hi:=hi) (Signed.levels L r) hJ
    (Signed.Compress.forms_eq w j r L σ c A M) (Signed.Compress.phase_eq _ o b)
    (fun v hv _ => exponents_pos w j r L (Sphere.shell B a lo hi J) c (A:=A) (D:=D) (v:=v) hv)

end ECSolve.FineDigits.SphereGrid
