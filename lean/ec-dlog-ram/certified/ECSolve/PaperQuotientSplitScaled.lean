import ECSolve.PaperQuotientSplitGates
import ECSolve.PaperUniformizerCoeffTerm

noncomputable section
namespace ECSolve.FineDigits.Signed
open ECIdentity Reassembly Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula
variable {A M g m h k D : ℕ}
  (q : Fin k → Choice g) (b : Fin k → ℕ) (e : Layout (Slots h q) (Fin k) m)
  (B : Presentation) (l : Level A m)
local notation "N₀" => Free.mass l (2*g) (levels e q)
local notation "R₀" => Jet (RingAt B N₀) M

def signWeight (M : ℕ) (p : Grid.Point m (2*g)) :=
  Grid.coeff l p * multiplier q b e A M p

structure Data (M D : ℕ) where
  r : ℕ
  W : ℕ
  U : ℕ
  S : Finset ℕ
  P : Fin (M+1) → Grid.Point m (2*g) → Polynomial ℤ
  v : Fin (M+1) → ∀ ℓ, ZMod ℓ → ZMod ℓ
  hs : ∀ ℓ ∈ S, ℓ.Prime
  hcard : budget (points q e A D).card W U + 4 ≤ S.card
  hd : ∀ ℓ ∈ S, r+1 < ℓ
  hp : ∀ i, ∀ y ∈ points q e A D, (P i y).natDegree ≤ r
  hw : ∀ y ∈ points q e A D, (Grid.coeff l y).natAbs ≤ W
  hu : ∀ i, ∀ y ∈ points q e A D, size (P i y) ≤ U
  hv : ∀ i, ∀ ℓ ∈ S, ∀ x, x ≠ 0 → v i ℓ x =
    sampled (points q e A D) (signWeight q b e l M) P i x

def result (X : Data q b e l M D) :=
  sampledJet B N₀ M X.r X.S (fun i ℓ => nonzero ℓ (X.v i ℓ))

theorem scaled_samples (X : Data q b e l M D)
    (u : Fin h → R₀ˣ) (z : Fin k → R₀ˣ) (t α β : R₀)
    (ht : t^(M+1) = 0) (ha : 0 < A) (hb : ∀ j, 0 < b j)
    (hy : ∀ j, b j ≤ (A^2+1)^g) (hc : M ≤ D*((A^2+1)^g)^2)
    (f : Grid.Point m (2*g) → R₀)
    (hf : ∀ y, α * lattice e q (join q u z) (join q (fun _ : Fin h => 1) b) z b M
      (A^2+1) t univ (output A (levels e q) y) * β = gates q e A b M (A^2+1) y * f y)
    (hP : ∀ i, ∀ y ∈ points q e A D, multiplier q b e A M y ≠ 0 →
      proj B N₀ (X.P i y) = jetCoeff B i (f y)) :
    result q b e B l X = jetDown B N₀ M (α * amplitude q u z b (A^2+1) M t * β) := by
  refine samples_exact B (points q e A D) (signWeight q b e l M) X.P X.S _
    X.hs X.hcard (fun ℓ h => Nat.lt_of_succ_lt (X.hd ℓ h)) X.hp
    (fun y hy => (multiplier_bound q b e l y).trans (X.hw y hy)) X.hu ?_
    (Free.mass_pos l _) _ ?_
  · intro i ℓ h x
    exact fill_sample (X.hs ℓ h) (X.hd ℓ h) _ _ _ _ (X.hp i) _ (X.hv i ℓ h) x
  intro i
  rw [← mul_assoc, mul_left_comm (N₀:R₀) α,
    ← amplitude_sum q u z b e l ht ha hb hy hc,Free.flatten,mul_sum,sum_mul,map_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [mul_left_comm α, mul_assoc, hf]
  have hcast : gates q e A b M (A^2+1) y = (multiplier q b e A M y : R₀) := by
    simp only [multiplier,gates,Int.cast_prod,gate_cast]
  rw [hcast,← mul_assoc,← Int.cast_mul,← zsmul_eq_mul,← zsmul_eq_mul,map_zsmul,signWeight]
  by_cases hz : multiplier q b e A M y = 0
  · simp [hz]
  rw [hP i y hy hz]


open Digits Scales TateAddition
attribute [local instance] Pullback.colOrder

theorem scale_map {R S ι : Type*} [CommRing R] [CommRing S] [LinearOrder ι] [Fintype ι]
    {a : ℕ} (f : R →+* S) (C : Joint.Bases R ι a)
    (v : Fin h → ι → ℤ) (w : Fin k → ι → ℤ) :
    f (scale b C v w) = scale b (Flatten.mapBases f C) v w := by
  simp only [scale,map_mul,map_prod,← unitMap_val,thetaScale,quotientScale,mixed,
    map_zpow,map_inv,Flatten.mapBases,Function.comp_apply]

variable {Y d n a : ℕ} (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms n a)
  (r : Fin (Edge.quotientCount w j.val) → Choice g)
  (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
local notation "N₁" => Free.mass l (2*g) (levels L r)
local notation "R₁" => Jet (RingAt B N₁) M

theorem vector_samples (X : Data r (Expand.mult w j) L l M D) (hb : 2 < n)
    {ha : 0 < a} {h : Col a → ℕ} (hv : RepresentsAll ha h w v)
    (z : Word n a) (C : Joint.Bases R₁ (Col a) (Edge.labelCount a)) (t : R₁)
    (ht : t^(M+1) = 0) (hA : 0 < A) (hY : Odd Y)
    (hy : Y ≤ (A^2+1)^g) (hc : M ≤ D*((A^2+1)^g)^2)
    (hP : ∀ i, ∀ p ∈ points r L A D, multiplier r (Expand.mult w j) L A M p ≠ 0 →
      proj B N₁ (X.P i p) = jetCoeff B i (signedValue C t
        (gridVector w j v r L A hb (residue p)) (assignment z p))) :
    let b := Expand.mult w j
    let U := fun i => ordinaryForm w j.val v (Expand.ordPerm w j i) z
    let Z := fun i => quotientForm w j.val v (Expand.quoPerm w j i) z
    let CC := Flatten.mapBases (jetDown B N₁ M) C
    result r b L B l X =
      scale b CC U Z * amplitude r (fun i => argument (U i) CC.U)
        (fun i => argument (Z i) CC.U) b (A^2+1) M (jetDown B N₁ M t) *
      (∏ i, CC.c i ^ externalForm w j.val v 0 (Expand.extPerm a i) z).val := by
  intro b U Z CC
  rw [scaled_samples r b L B l X (fun i => argument (U i) C.U)
    (fun i => argument (Z i) C.U) t (scale b C U Z)
    (∏ i, C.c i ^ externalForm w j.val v 0 (Expand.extPerm a i) z).val ht hA
    (fun i => (Expand.mult_bounds hY j i).1) (fun i => (Expand.mult_bounds hY j i).2.1.trans hy)
    hc _ (fun p => gridVector_eq w j v r L A hb hv z p M C t) hP]
  simp only [map_mul,scale_map,map_amplitude,← unitMap_val,map_prod,map_zpow,
    CC,Flatten.mapBases,Function.comp_def,argument_map]

end ECSolve.FineDigits.Signed
