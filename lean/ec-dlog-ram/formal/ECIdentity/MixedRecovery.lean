import ECIdentity.Reassembly
import ECIdentity.JetQuotient
import ECIdentity.Flatten

/-!
# Reconstruction for a mixed product of actual universal net expressions

This joins the signed confluent determinant, the homogenized odd
division polynomial, the common parameter and the arithmetic recovery.
The auxiliary data use *the same index vectors* as the target sum.
Their bases and their vertical coordinates are allowed to differ.

The remaining input on each auxiliary branch is a local value in the
truncated series ring. This file does not assume equality of values in
different characteristics or require a division by a vanishing net value.
-/

noncomputable section

namespace ECIdentity.MixedRecovery

open Finset JetHeight JetQuotient JetSpecialize Reassembly

variable {ι γ μ ν ρ : Type*}

/-- A box of simultaneous products. The first group consists of ordinary
net values. The second consists of their odd regular quotients. -/
structure Mixed (ι γ μ ν : Type*) [Fintype ι] where
  box : Finset γ
  first : ι
  H : ℕ
  b : ν → ℕ
  v : γ → μ → ι → ℤ
  w : γ → ν → ι → ℤ
  hv : ∀ z ∈ box, ∀ i, ∑ j, (v z i j).natAbs ≤ H
  hw : ∀ z ∈ box, ∀ i, ∑ j, (w z i j).natAbs ≤ H
  odd : ∀ i, Odd (b i)

variable [Fintype ι] [LinearOrder ι]

/-- A point of the open universal coordinate ring at a given assignment. -/
structure Fibre {A : Type*} [CommRing A] (x : Var ι → A) where
  φ : OpenRing ι →+* A
  restrict : φ.comp (includeGround ι) = subst x

namespace Fibre

variable {A : Type*} [CommRing A] {x : Var ι → A}

def atPoints (W : WeierstrassCurve A) (X Y : ι → A)
    (hpt : ∀ j, W.toAffine.Equation (X j) (Y j)) (hD : IsUnit (D W X)) :
    Fibre (assignments W X Y) :=
  ⟨atOpenPoints W X Y hpt hD, specialize_ground W X Y hpt hD⟩

theorem acts (t : Fibre x) (p : Ground ι) :
    t.φ (includeGround ι p) = subst x p := by
  rw [← RingHom.comp_apply, t.restrict]

theorem unit (t : Fibre x) : IsUnit (t.φ (delta ι)) :=
  (denominator_unit ι).map t.φ

theorem denominator_at (W : WeierstrassCurve A) (X Y : ι → A)
    (hpt : ∀ j, W.toAffine.Equation (X j) (Y j)) (hD : IsUnit (D W X)) :
    (atPoints W X Y hpt hD).φ (delta ι) = D W X :=
  specialize_delta W X Y hpt hD

end Fibre

namespace Mixed

variable [Fintype μ] [Fintype ν]

def exponent (M : Mixed ι γ μ ν) :=
  Fintype.card μ * M.H^2 + (M.H+2)^2 * ∑ j, M.b j ^ 2

def sizeFactor (M : Mixed ι γ μ ν) := (Fintype.card ι)^2 * M.exponent

def value (M : Mixed ι γ μ ν) (z : γ) : OpenRing ι :=
  (∏ i, signedValue (M.v z i)) * ∏ j, quotient M.first (M.b j) (M.w z j)

/-- A common degree and mass bound for every point in the box. -/
theorem representative_exists (M : Mixed ι γ μ ν) :
    ∃ F : γ → Ground ι, ∀ z ∈ M.box,
      Reduced (F z) ∧ Bound (F z) (25*M.sizeFactor) (2^(123*M.sizeFactor)) ∧
      includeGround ι (F z) = delta ι ^ M.exponent * M.value z := by
  classical
  suffices ∀ z : γ, ∃ f : Ground ι, z ∈ M.box →
      Reduced f ∧ Bound f (25*M.sizeFactor) (2^(123*M.sizeFactor)) ∧
      includeGround ι f = delta ι ^ M.exponent * M.value z by
    choose F hF using this
    exact ⟨F,hF⟩
  intro z
  by_cases hz : z ∈ M.box
  · obtain ⟨p,⟨hr,hb,he⟩,_⟩ := mixed_product univ univ (M.v z) (M.w z)
      M.first M.b M.H (fun i _ => M.hv z hz i) (fun j _ => M.hw z hz j)
      (fun j _ => M.odd j)
    rw [card_univ] at hb he
    refine ⟨p,fun _ => ⟨hr,?_,he⟩⟩
    change Budget p (25*(Fintype.card ι)^2*M.exponent)
      (41*(Fintype.card ι)^2*M.exponent) at hb
    rw [mul_assoc 25, mul_assoc 41] at hb
    change Budget p (25*M.sizeFactor) (41*M.sizeFactor) at hb
    rw [Budget, show 8 = (2:ℕ)^3 by decide, ← pow_mul, ← mul_assoc] at hb
    exact hb
  · exact ⟨0,fun h => (hz h).elim⟩

/-- Evaluate an integer representative in any admissible fibre.
There is no geometric nonvanishing assumption on the net indices. -/
theorem specialize {A : Type*} [CommRing A] {x : Var ι → A} (T : Fibre x)
    (M : Mixed ι γ μ ν) {z : γ} {f : Ground ι}
    (hf : includeGround ι f = delta ι ^ M.exponent * M.value z) :
    subst x f = T.φ (delta ι)^M.exponent * T.φ (M.value z) := by
  rw [← T.acts, hf, map_mul, map_pow]

def sumAt {A : Type*} [CommRing A] {x : Var ι → A} (M : Mixed ι γ μ ν)
    (T : Fibre x) (r : Finset ρ) (c : ρ → A) (p : γ → ρ → ℕ) :=
  ∑ z ∈ M.box, T.φ (M.value z) * ∏ j ∈ r, c j ^ p z j

theorem numerator_eq {A : Type*} [CommRing A] {x : Var ι → A} (T : Fibre x)
    (M : Mixed ι γ μ ν) (r : Finset ρ) (c : ρ → A) (p : γ → ρ → ℕ)
    {F : γ → Ground ι} (hf : ∀ z ∈ M.box,
      includeGround ι (F z) = delta ι ^ M.exponent * M.value z) :
    numerator M.box r F x c p = T.φ (delta ι)^M.exponent * M.sumAt T r c p := by
  rw [numerator, sumAt, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [specialize T M (hf z hz), mul_assoc]

section FinitelyManyBranches

open Uniqueness (cut)
open Flatten (Jet)
open PowerSeries (trunc constantCoeff)

/-- Local inputs for exactly one auxiliary characteristic. The roots,
the specialized open curve and the computed values are attached to
the finite jet. No data in other characteristics are identified here. -/
structure Frame (M : Mixed ι γ μ ν) (K ℓ : ℕ) (x : Var ι → Polynomial ℤ) where
  y : ι → Bool → PowerSeries (ZMod ℓ)
  hy : ∀ i, IsUnit (constantCoeff (y i true) - constantCoeff (y i false))
  fib : ∀ ε : ι → Bool, Fibre (cut (ZMod ℓ) K ∘
    replaceY (jetMap ℓ ∘ x) (fun i => y i (ε i)))

structure Local (M : Mixed ι γ μ ν) (K ℓ : ℕ) (x : Var ι → Polynomial ℤ)
    extends Frame M K ℓ x where
  result : (ι → Bool) → Jet (ZMod ℓ) K

variable {M : Mixed ι γ μ ν} {K ℓ : ℕ} {x : Var ι → Polynomial ℤ}

namespace Local

def exact (P : Local M K ℓ x) (r : Finset ρ) (c : ρ → Polynomial ℤ) (p : γ → ρ → ℕ) :=
  ∀ ε, P.result ε = M.sumAt (P.fib ε) r (cut (ZMod ℓ) K ∘ jetMap ℓ ∘ c) p

def data (P : Local M K ℓ x) : Data ι ℓ where
  y := P.y
  w := fun i t => (jetMap ℓ (x (.y i)) - P.y i (!t)) * Ring.inverse (P.y i t - P.y i (!t))
  value := fun ε => Flatten.seriesLift ((P.fib ε).φ (delta ι)^M.exponent * P.result ε)

theorem weights (P : Local M K ℓ x) (i : ι) (t : Bool) :
    P.data.w i t * (P.y i t - P.y i (!t)) = jetMap ℓ (x (.y i)) - P.y i (!t) := by
  have hu : IsUnit (P.y i t - P.y i (!t)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [map_sub]
    cases t with
    | true => exact P.hy i
    | false => simpa only [neg_sub, Bool.not_false] using (P.hy i).neg
  dsimp only [data]
  rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

/-- The computed branch sum is used only in its own auxiliary ring.
This supplies the third condition of Reassembly.Good from the
universal determinant and quotient, not from the unknown polynomial. -/
theorem good (P : Local M K ℓ x) (r : Finset ρ) (c : ρ → Polynomial ℤ) (p : γ → ρ → ℕ)
    (hP : P.exact r c p) {F : γ → Ground ι} (hf : ∀ z ∈ M.box,
      includeGround ι (F z) = delta ι ^ M.exponent * M.value z) :
    Good K M.box r F x c p P.data := by
  refine ⟨P.hy,fun i t => congrArg (trunc (K+1)) (P.weights i t),?_⟩
  intro ε
  rw [← Flatten.cut_iff_trunc]
  dsimp only [data]
  rw [Flatten.lift_eq, numerator_map, M.numerator_eq (P.fib ε) _ _ _ hf, hP ε]

end Local

variable {S : Finset ℕ}

/-- Values at primes not selected by the algorithm are never consulted. -/
def allData (P : ∀ i : ℕ, i ∈ S → Local M K i x) (ℓ : ℕ) : Data ι ℓ :=
  if h : ℓ ∈ S then (P ℓ h).data else ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩

theorem allData_at (P : ∀ i : ℕ, i ∈ S → Local M K i x) (h : ℓ ∈ S) :
    allData P ℓ = (P ℓ h).data := by
  rw [allData, dif_pos h]

end FinitelyManyBranches

section Combine

variable {k : Type*} [Field k]

def truncation (M : Mixed ι γ μ ν) (E : Encoding k) (r : Finset ρ) (J : ρ → ℕ) :=
  degreeLimit E.m (25*M.sizeFactor) (∑ i ∈ r, J i) (Fintype.card ι)

def bits (M : Mixed ι γ μ ν) (r : Finset ρ) (J : ρ → ℕ) (C : ℕ) :=
  bitLimit (123*M.sizeFactor) M.box.card (25*M.sizeFactor)
    (∑ i ∈ r, J i) (Fintype.card ι) C

/-- Reconstruct a full product sum from exact values of its finite
auxiliary branches. All claims on the integer representative are
discharged by the signed determinant and division-polynomial bounds. -/
theorem exact_mixed (M : Mixed ι γ μ ν) (E : Encoding k)
    {x : Var ι → k} (T : Fibre x) (r : Finset ρ) (b : ρ → k) (q : γ → ρ → ℤ)
    (J : ρ → ℕ) (c : ι → ℤ) {C : ℕ}
    (hC : 1 + E.m*E.p ≤ C) (hc : ∀ i, (c i).natAbs + E.m*E.p ≤ C)
    (hb : ∀ i ∈ r, b i ≠ 0)
    (hq : ∀ z ∈ M.box, ∀ i ∈ r, |q z i| ≤ (J i : ℤ))
    {S : Finset ℕ} (hS : ∀ i ∈ S, i.Prime) (hN : M.bits r J C + 4 ≤ S.card)
    (P : ∀ ℓ : ℕ, ℓ ∈ S → Local M (M.truncation E r J) ℓ (E.family c x))
    (hP : ∀ ℓ hℓ, (P ℓ hℓ).exact r (fun i => E.lift 1 (b i)) (shifted q J)) :
    let K := M.truncation E r J
    readValue K S (fun ℓ => join K (allData P ℓ)) E.α /
        (T.φ (delta ι)^M.exponent * ∏ i ∈ r, b i ^ J i) =
      ∑ z ∈ M.box, T.φ (M.value z) * ∏ i ∈ r, b i ^ q z i := by
  intro K
  obtain ⟨F,hF⟩ := M.representative_exists
  have he := fun z hz => (hF z hz).2.2
  have hG : ∀ ℓ ∈ S, Good K M.box r F (E.family c x) (fun i => E.lift 1 (b i))
      (shifted q J) (allData P ℓ) := by
    intro ℓ hℓ
    rw [allData_at P hℓ]
    exact (P ℓ hℓ).good _ _ _ (hP ℓ hℓ) he
  exact exact_lifted E x b q J c hC hc (fun z hz => (hF z hz).2.1)
    (fun z hz => (hF z hz).1) hq hS hN (allData P) hG
    (pow_ne_zero _ T.unit.ne_zero) hb (fun z hz => M.specialize T (he z hz))

end Combine

end Mixed
end ECIdentity.MixedRecovery

#print axioms ECIdentity.MixedRecovery.Fibre.acts
#print axioms ECIdentity.MixedRecovery.Fibre.unit
#print axioms ECIdentity.MixedRecovery.Fibre.denominator_at
#print axioms ECIdentity.MixedRecovery.Mixed.representative_exists
#print axioms ECIdentity.MixedRecovery.Mixed.specialize
#print axioms ECIdentity.MixedRecovery.Mixed.numerator_eq
#print axioms ECIdentity.MixedRecovery.Mixed.Local.weights
#print axioms ECIdentity.MixedRecovery.Mixed.Local.good
#print axioms ECIdentity.MixedRecovery.Mixed.allData_at
#print axioms ECIdentity.MixedRecovery.Mixed.exact_mixed

