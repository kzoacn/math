import ECSolve.PaperQuotientSplitOrdered
import ECSolve.PaperUniformizerCoeffSetup

noncomputable section
namespace ECSolve.FineDigits.Signed
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula
open Digits Scales TateAddition
attribute [local instance] Pullback.colOrder
variable {A M g m D Y d n a : ℕ}
    (B : Presentation) (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms n a)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level A m)
local notation "N₁" => Free.mass l (2*g) (levels L r)

theorem entry_down {K R : Type*} [CommRing K] [CommRing R] (f : K →+* R)
    (C : Inputs K a) (z : Word n a) (t : K) :
    f (entry w j v r M A z C t) =
      entry w j v r M A z (Flatten.mapBases f C) (f t) := by
  simp only [entry,map_mul,scale_map,map_amplitude,Function.comp_def,argument_map,
    Joint.external,map_prod,zp_map,Flatten.mapBases]

theorem entry_grid {K : Type*} [CommRing K] (C : Inputs K a) {t : K}
    (hb : 2 < n) {ha : 0 < a} {h : Col a → ℕ} (hv : RepresentsAll ha h w v)
    (z : Word n a) (ht : t^(M+1) = 0) (hA : 0 < A) (hY : Odd Y)
    (hy : Y ≤ (A^2+1)^g) (hc : M ≤ D*((A^2+1)^g)^2) :
    (N₁:K) * entry w j v r M A z C t =
    ∑ p ∈ points r L A D, (signWeight r (Expand.mult w j) L l M p:K) *
      signedValue (reorder C) t (gridVector w j v r L A hb (residue p)) (assignment z p) := by
  unfold entry
  dsimp only
  have h₁ (i) := Expand.mult_bounds hY j i
  rw [← mul_assoc, mul_left_comm (N₁:K),← amplitude_sum r _ _ _ L l ht hA
    (fun i => (h₁ i).1) (fun i => (h₁ i).2.1.trans hy) hc,
    Free.flatten,mul_sum,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  have he := gridVector_eq w j v r L A hb hv z p M (reorder C) t
  have ex : (∏ i, (reorder C).c i ^ externalForm w j.val v 0 (Expand.extPerm a i) z).val =
      Joint.external C (fun i => externalForm w j.val v 0 i z) := by
    simp only [reorder,Function.comp_apply,Joint.external,Boxes.zp]
    rw [(Expand.extPerm a).prod_comp (fun i => C.c i ^ externalForm w j.val v 0 i z)]
    exact map_prod (Units.coeHom K) (fun i => C.c i ^ externalForm w j.val v 0 i z) univ
  dsimp only at he
  rw [ex] at he
  have hcast : (multiplier r (Expand.mult w j) L A M p:K) =
      gates r L A (Expand.mult w j) M (A^2+1) p := by
    simp only [multiplier,gates,Int.cast_prod,gate_cast]
  rw [mul_left_comm _ (Grid.coeff l p:K),mul_assoc,signWeight,Int.cast_mul,hcast,mul_assoc (Grid.coeff l p:K) (gates ..)]
  exact congrArg ((Grid.coeff l p:K) * ·) he


def plain (N M : ℕ) (C : Inputs (PowerSeries B.K) a) : Inputs (Jet (RingAt B N) M) a :=
  {lifted B N M C with c := unitJet B N M ∘ C.c}

theorem down_plain (N M : ℕ) (C : Inputs (PowerSeries B.K) a) :
    Flatten.mapBases (jetDown B N M) (plain B N M C) =
    Flatten.mapBases (cut B.K M) C := by
  simp only [Flatten.mapBases,plain,lifted,Function.comp_def,down_unit]

def represents (X : Data r (Expand.mult w j) L l M D) (hb : 2 < n)
    (s : Finset (Word n a)) (C : Inputs (PowerSeries B.K) a) (t : PowerSeries B.K) : Prop :=
  ∀ i, ∀ p ∈ points r L A D, multiplier r (Expand.mult w j) L A M p ≠ 0 →
    proj B N₁ (X.P i p) = ∑ z ∈ s, jetCoeff B i (signedValue (lifted B N₁ M C)
      (cut _ M (series B N₁ t)) (gridVector w j v r L A hb (residue p)) (assignment z p))

theorem batch_grid (X : Data r (Expand.mult w j) L l M D) (hb : 2 < n)
    {ha : 0 < a} {h : Col a → ℕ} (hv : RepresentsAll ha h w v)
    (s : Finset (Word n a)) (C : Inputs (PowerSeries B.K) a) (t : PowerSeries B.K)
    (ht : t.constantCoeff = 0) (hA : 0 < A) (hY : Odd Y)
    (hy : Y ≤ (A^2+1)^g) (hc : M ≤ D*((A^2+1)^g)^2)
    (hP : represents B w j v r L l X hb s C t) :
    result r (Expand.mult w j) L B l X =
      ∑ z ∈ s, entry w j v r M A z (Flatten.mapBases (cut B.K M) C) (cut B.K M t) := by
  have ht' : (series B N₁ t).constantCoeff = 0 := by
    rw [series,PowerSeries.constantCoeff_mk,PowerSeries.coeff_zero_eq_constantCoeff,ht,map_zero]
  trans jetDown B N₁ M (∑ z ∈ s, entry w j v r M A z (plain B N₁ M C) (cut _ M (series B N₁ t)))
  · refine samples_exact B (points r L A D) (signWeight r (Expand.mult w j) L l M) X.P X.S _
      X.hs X.hcard (fun ℓ h => Nat.lt_of_succ_lt (X.hd ℓ h)) X.hp
      (fun y hy => (multiplier_bound _ _ _ l y).trans (X.hw y hy)) X.hu ?_
      (Free.mass_pos l _) _ ?_
    · intro i ℓ h x
      exact fill_sample (X.hs ℓ h) (X.hd ℓ h) _ _ _ _ (X.hp i) _ (X.hv i ℓ h) x
    intro i
    simp only [mul_sum,entry_grid w j v r L l _ hb hv _ (cut_nilpotent _ ht' M) hA hY hy hc,map_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    by_cases hh : multiplier r (Expand.mult w j) L A M p = 0
    · simp [signWeight,hh]
    rw [hP i p hp hh,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← zsmul_eq_mul,← zsmul_eq_mul,map_zsmul]
    rfl
  · have he : jetDown B N₁ M (cut _ M (series B N₁ t)) = cut B.K M t :=
      congrArg (cut B.K M) (down_series B N₁ t)
    simp only [map_sum,entry_down,down_plain,he]

end ECSolve.FineDigits.Signed
