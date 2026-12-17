import ECSolve.PaperFineList

/-! The grid and degree arguments require only affine coordinates and
their bounds. The shift index is retained for compatibility with RepresentsAll. -/
namespace ECSolve.FineDigits
open ECIdentity Digits Finset
attribute [local instance] Pullback.colOrder
variable {B a Y d : ℕ}

set_option linter.unusedVariables false in
def BoundedForms (ha : 0 < a) (h : Col a → ℕ) (w : Word Y d)
    (v : Pullback.Forms B a) : Prop :=
  ∀ m u, Admissible w m u →
    (∀ i, IntAffine fun z => v m u z i) ∧
    (∀ z i, |v m u z i| ≤ (envelope B a (first ha) i : ℤ)) ∧
    (∀ z, (∑ i, |v m u z i|) ≤ Pullback.Hbound B a)

variable {ha : 0 < a} {h : Col a → ℕ} {w : Word Y d} {v : Pullback.Forms B a}

theorem RepresentsAll.bounded (hv : RepresentsAll ha h w v) : BoundedForms ha h w v :=
  fun m u hm => ⟨(hv m u hm).1,(hv m u hm).2.1,(hv m u hm).2.2.1⟩

namespace BoundedForms
open Pullback
theorem total_quadratic (hv : BoundedForms ha h w v)
    {j : ℕ} (hj : j < (schedule w).length) (a : Label (Col a)) :
    Quadratic (fun z => external w v z j a) := by
  have hq (m u : ℕ) (hm : Admissible w m u) :
      Quadratic (fun z => exponent (v m u z) a) :=
    exponent_quadratic (hv _ _ hm).1 a
  have hm : Admissible w (endpoint w (j+1) + endpoint w j) 2 :=
    Or.inr (Or.inl ⟨j,rfl,rfl⟩)
  have hs (i) : Admissible w (endpoint w i) 1 := Or.inl ⟨i,rfl,rfl⟩
  obtain ⟨hh,hk⟩ := quotient_admissible hj
  have h₁ := (hq _ _ hh).nsmul ((piece w j).1^2-1)
  have h₂ := Quadratic.sum (s:=range (piece w j).2)
    (f:=fun k z => (Y^2-1) • exponent (v (Y^k) 0 z) a)
    (fun k h => (hq _ _ (hk k h)).nsmul _)
  have h₃ := hq _ _ hm
  have h₄ := Quadratic.sum (s:=Telescope.rest (schedule w).length j)
    (f:=fun i z => (2:ℕ) • exponent (v (endpoint w i) 1 z) a)
    (fun i _ => (hq _ _ (hs i)).nsmul 2)
  simp only [external, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  exact ((h₁.add h₂).add h₃).add h₄

theorem external_poly (hv : BoundedForms ha h w v) {j : ℕ} (hj : j < (schedule w).length)
    (i : Fin (Edge.labelCount a)) :
    Joint.Poly Joint.digitsVec 2 (externalForm w j v 0 i) := by
  exact (Edge.quadratic_poly (hv.total_quadratic hj (Edge.label a i))).add
    (Joint.Poly.const (0 : ℤ))

end BoundedForms
end ECSolve.FineDigits
