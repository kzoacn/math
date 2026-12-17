import ECSolve.DegreeEdge
import ECIdentity.TateAddition

/-!
# Projection of digit prefixes through ring homomorphisms

The odd multiplier bound suffices to transfer quotient factors. Equality
of even-indexed quotient values on the two sides is unnecessary.
-/

noncomputable section
namespace ECSolve.Degree

open Finset ECSolve.Height ECIdentity ECIdentity.Digits ECIdentity.TateAddition

attribute [local instance] Pullback.colOrder

variable {ι K R S : Type*} [CommRing K] [CommRing R] [CommRing S] {B d : ℕ}

def values (F : Frame (Col d → ℤ) R) (c : Edge.Label d → Rˣ) : Edge.Values R d where
  W := F.W
  C := Division.regular F.curve F.W F.e 0
  c := c

/-- A projection compatible with the two kinds of factors and the external
units. The regular formula makes the quotient component functorial. -/
structure Maps (σ : R →+* S) (U : Edge.Values R d) (U' : Edge.Values S d) : Prop where
  ordinary : ∀ q, σ (U.W q) = U'.W q
  quotient : ∀ b, Odd b → ∀ q, σ (U.C b q) = U'.C b q
  external : ∀ i, unitMap σ (U.c i) = U'.c i

namespace Maps

variable {σ : R →+* S} {U : Edge.Values R d} {U' : Edge.Values S d} {w : Word B d}

theorem of_frame {F : Frame (Col d → ℤ) R} {G : Frame (Col d → ℤ) S}
    {c : Edge.Label d → Rˣ}
    (hW : σ ∘ F.W = G.W) (ha : σ F.a = G.a) (hr : σ F.r = G.r)
    (hs : σ F.s = G.s) (he : F.e = G.e)
    (hW' : U'.W = G.W)
    (hC' : ∀ b, Odd b → ∀ q, Division.regular G.curve G.W G.e 0 b q = U'.C b q)
    (hc : ∀ i, unitMap σ (c i) = U'.c i) :
    Maps σ (values F c) U' := by
  have hE : WeierstrassCurve.map F.curve σ = G.curve := by
    simp only [Frame.curve, WeierstrassCurve.map, ha, hr, hs, map_zero]
  refine ⟨fun q => congrFun (hW.trans hW'.symm) q, ?_, hc⟩
  intro b hb q
  rw [values]
  change σ (Division.regular F.curve F.W F.e 0 b q) = _
  rw [Division.map_regular, hE, hW, he, map_zero]
  exact hC' b hb q

theorem listed (p : Maps σ U U') (hB : Odd B) {j : ℕ} (hj : j < (schedule w).length)
    (v : Pullback.Forms B d) (δ : Edge.Label d → ℤ) (z : Word B d) :
    σ (Edge.listed U w j v δ z) = Edge.listed U' w j v δ z := by
  simp only [Edge.listed, map_mul, map_prod, p.ordinary, zp_map, p.external]
  have hq (i : Fin (Edge.quotientCount w j)) (q) :=
    p.quotient _ (Edge.multiplier_bounds hB hj i).2.2 q
  simp only [hq]

theorem prefixList (p : Maps σ U U') (hB : Odd B) (v : Pullback.Forms B d)
    (δ : Edge.Label d → ℤ) (u : Word B d) :
    σ (Edge.prefixList U w v δ u) = Edge.prefixList U' w v δ u := by
  simp only [Edge.prefixList, map_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun z _ => p.listed hB j.isLt v δ z

end Maps

theorem values_prefixList {V : Vars ι K R} {D : R} {L : ℕ}
    {F : Frame (Col d → ℤ) R} (c : Edge.Label d → Kˣ)
    {w : Word B d} {v : Pullback.Forms B d} {hd : 0 < d} {h : Col d → ℕ}
    (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (hD : Poly V L D) (ha : Poly V 1 F.a) (hr : Poly V 1 F.r) (hs : Poly V 1 F.s)
    (he : ∀ i, (F.e i).natAbs ≤ 1)
    (hW : ∀ q : Col d → ℤ, (∀ i, (q i).natAbs ≤ radius B d + 1) →
      Poly V L (D * F.W q)) (δ : Edge.Label d → ℤ) (u : Word B d) :
    Poly V ((L+1)*exponent B d)
      (D^exponent B d * Edge.prefixList (values F (unitMap V.C ∘ c)) w v δ u) :=
  prefixList (F := F) (c := c) hB hv hD ha hr hs he hW (fun _ _ _ => rfl) rfl δ u

end ECSolve.Degree
