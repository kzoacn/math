import ECSolve.Lifted
import ECIdentity.Flatten
import ECIdentity.Edge

/-!
# Actual bases of a marked series path

The external units are independent of the ordinary net and quotient
factors. For a pullback over the ground field they can be supplied as
constant series.
-/

noncomputable section
namespace ECSolve.Expand

open PowerSeries ECIdentity ECIdentity.Joint ECIdentity.Flatten ECIdentity.Digits
open ECIdentity.TateAddition

variable {ι K : Type*} [Field K] {a a' d : ℕ}

section Path
variable [LinearOrder ι] {z : ι → K} {o : ι}
    (P : Chart.Path z o) (h : Chart.Seeds z o) (c : Fin a → K⟦X⟧ˣ)

def pathBases : Bases K⟦X⟧ ι a where
  g := (P.main h).g
  lam := (P.main h).lam
  U := P.arg h
  x := P.single h
  y := P.pair h
  c := c

theorem path_lam : (pathBases P h c).lam.val = lambdaSeries (P.main h).t :=
  (P.main h).lam_eq

variable [Fintype ι]

theorem path_net :
    seriesNet (P.main h).t (pathBases P h c).g (pathBases P h c).U
      (pathBases P h c).x (pathBases P h c).y = P.net h := rfl

theorem path_quotient (c' : Fin a' → K⟦X⟧ˣ) :
    quotientSeries (P.main h).t (pathBases P h c) =
      quotientSeries (P.main h).t (pathBases P h c') := rfl

end Path

attribute [local instance] Pullback.colOrder

variable {z : Col d → K} {o : Col d} (P : Chart.Path z o) (h : Chart.Seeds z o)

def liftUnits (c : Edge.Label d → Kˣ) : Edge.Label d → K⟦X⟧ˣ := unitMap C ∘ c

theorem liftUnits_eval (c : Edge.Label d → Kˣ) (q : Edge.Label d → ℤ) :
    Pullback.evaluate (liftUnits c) q = C (Pullback.evaluate c q) := by
  rw [Pullback.evaluate_prod, Pullback.evaluate_prod]
  change _ = (unitMap C (∏ a, c a ^ q a)).val
  rw [map_prod]
  simp only [liftUnits, Function.comp_apply, map_zpow]

def pathValues (c : Edge.Label d → K⟦X⟧ˣ) : Edge.Values K⟦X⟧ d where
  W := P.net h
  C := quotientSeries (P.main h).t (pathBases P h (c ∘ Edge.label d))
  c := c

theorem path_listed {B : ℕ} (c : Edge.Label d → Kˣ) (w : Word B d) (j : ℕ)
    (v : Pullback.Forms B d) (x : Word B d) :
    Edge.listed (pathValues P h (liftUnits c)) w j v 0 x =
      affineTerm w (P.net h) (pathValues P h (liftUnits c)).C v x j *
        C (Pullback.evaluate c (Pullback.total w v x j)) := by
  rw [Edge.listed_original, ← liftUnits_eval]
  rfl

end ECSolve.Expand
