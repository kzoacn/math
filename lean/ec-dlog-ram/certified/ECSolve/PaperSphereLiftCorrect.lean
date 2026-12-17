import ECSolve.PaperSphereLiftBranch

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead ECIdentity Joint FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup
open FineDigits.Signed.Compress FineDigits.Newton.Formula Digits
attribute [local instance] Pullback.colOrder
variable {a Y d d₀ : ℕ}

theorem branch_correct (B : Presentation) (M A g R : ℕ) (hb : 2 < Sphere.alphabet R a)
    (w : Digits.Word Y d) (ha : 0 < a) (h : Col a → ℕ)
    (T : Family.Data (Col a) B.K) (c : Edge.Label a → B.Kˣ)
    (den : ℕ → ℕ) (hden : ∀ m, den m = (allLevel A m).D)
    (hd : d₀+1 < B.q) (hΔ : T.F.curve.Δ ≠ 0) :
    let t := (chart B M T.o T.F.a T.F.r T.F.s T.x T.z c).val
    ∃ f : ∀ ε, Shift B T ε,
      SphereOuter.Correct B w R (Sphere.forms R ha h) T c hb f (eta B d₀) (eta_ne B hd) A M
        (branchData B M A d₀ g hb w (Sphere.forms R ha h) t den) := by
  have ht := (chart_spec B M T c hΔ).2.2
  choose V he hv using fun ε => (ht ε).2.2
  refine ⟨fun ε => ⟨_,(ht ε).1,(ht ε).2.1,V ε,he ε⟩, ?_⟩
  intro ε j q i r ℓ x
  exact branchData_eq B M A d₀ g hb w (Sphere.forms R ha h) _ den ε j q (V ε) _
    (hv ε) (hden _) hd i r ℓ x

end ECSolve.ShortBox.Teich.RAM
