import ECSolve.PaperSphereLiftRebuild
import ECSolve.PaperSphereCRTNode
namespace ECSolve.ShortBox.Teich.RAM
open FineDigits
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula Digits Signed Signed.Compress
open scoped Classical
attribute [local instance] Pullback.colOrder
variable {A g m Y d a d₀ : ℕ}
    (B : Presentation) (w : Digits.Word Y d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level A m) (R lo hi J : ℕ)

open SphereOuter
variable (v : Pullback.Forms (Sphere.alphabet R a) a) (hb : 2 < Sphere.alphabet R a)
    (s : ℕ) (V : (PowerSeries B.K)ˣ) (C : Inputs (PowerSeries B.K) a)
    (M D : ℕ)
local notation "N₁" => Free.mass l (2*g) (levels L r)
variable (η : Fin (d₀+1) → B.K) (hη : ∀ i, η i ≠ 0)
    (data : Fin (d₀+1) → Coset m (2*g) → ∀ ℓ, ZMod ℓ → SlotsFor a m g → ZMod ℓ)

theorem recover_eq (hA : 0 < A) (hJ : J ≤ Sphere.radius R a)
    (he : ∀ i c ℓ x, data i c ℓ x = localBases B w j v r L l hb s V C M
      (unitOf B N₁ (η i) (hη i)) c x) (k : ℕ) (hk : k < M+1) :
    value B N₁ (rebuild B N₁ η (auxDegree B (Sphere.alphabet R a) a A m D g) (M+1)
      (fun i => SphereCRT.node B w j r L l R lo hi J M D (data i))).val[k] =
        (SphereOuter.recover B w j r L l R lo hi J M D η data).coeff k := by
  unfold SphereOuter.recover SphereOuter.atNode
  refine rebuild_eq B N₁ (Free.mass_pos _ _) η _ _ _ _ _ ?_ k hk
  intro i z _
  exact SphereCRT.node_eq B w j r L l R lo hi J v hb s V C M D
    (unitOf B N₁ (η i) (hη i)) (data i) hA hJ (he i) z

end ECSolve.ShortBox.Teich.RAM
