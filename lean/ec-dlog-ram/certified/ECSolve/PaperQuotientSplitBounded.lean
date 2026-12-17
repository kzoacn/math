import ECSolve.PaperFineBoundedForms
import ECSolve.PaperQuotientSplitNewtonFinish

/-! Evaluate the compressed grid using only the affine and magnitude
parts of the digit representation. No identity of shifted columns is used. -/
noncomputable section
namespace ECSolve.FineDigits.Newton.Formula
open ECIdentity Joint Digits Finset
attribute [local instance] Pullback.colOrder
variable {B a n Y d j : ℕ} {ha : 0 < a} {h : Col a → ℕ} {w : Word Y d}
  {v : Pullback.Forms B a}

theorem digits_eval_bounded (hb : 2 < B) (hv : BoundedForms ha h w v) (hj : j < (schedule w).length)
    (X : Fin a → Formula n) (x : Fin n → ℤ) (z : Word B a)
    (hx : ∀ i, eval x (X i) = digitsVec z i) :
    (∀ i u, eval x (ordinaryDigits hb w j v X i u) = ordinaryForm w j v i z u) ∧
    (∀ i u, eval x (quotientDigits hb w j v X i u) = quotientForm w j v i z u) ∧
    (∀ i, eval x (externalDigits hb w j v X i) = externalForm w j v 0 i z) :=
  ⟨fun i u => affine_eq hb ((hv _ _ (Edge.ordinary_admissible w j i)).1 u) X x z hx,
   fun i u => affine_eq hb ((hv _ _ (Edge.quotient_admissible hj i)).1 u) X x z hx,
   fun i => quad_eq hb (hv.external_poly hj i) X x z hx⟩

end ECSolve.FineDigits.Newton.Formula

namespace ECSolve.FineDigits.Newton.Formula
open ShortBox.Lifted.Grid Signed ECIdentity Joint Boxes Scales ExplicitPowers Finset Digits
variable {m g n h k B a d Y : ℕ} {R ι : Type*} [CommRing R]

attribute [local instance] Pullback.colOrder
variable (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms B a)
  (q : Fin (Edge.quotientCount w j.val) → Choice g)
  (L : Layout (Slots (Edge.ordinaryCount w j.val) q) (Fin (Edge.quotientCount w j.val)) m)
  (A : ℕ)

theorem gridVector_eq_bounded (hb : 2 < B) {ha : 0 < a} {h : Col a → ℕ} (hv : BoundedForms ha h w v)
    (z : Word B a) (p : Point m (2*g)) (M : ℕ) (C : Bases R (Col a) (Edge.labelCount a))
    (t : R) :
    let b := Expand.mult w j
    let u := fun i => ordinaryForm w j.val v (Expand.ordPerm w j i) z
    let r := fun i => quotientForm w j.val v (Expand.quoPerm w j i) z
    let y := fun i => argument (u i) C.U
    let z' := fun i => argument (r i) C.U
    Signed.scale b C u r * lattice L q (Signed.join q y z')
      (Signed.join q (fun _ : Fin (Edge.ordinaryCount w j.val) => 1) b)
      z' b M (A^2+1) t univ (output A (levels L q) p) *
      (∏ i, C.c i ^ externalForm w j.val v 0 (Expand.extPerm a i) z).val =
      gates q L A b M (A^2+1) p *
        signedValue C t (gridVector w j v q L A hb (residue p)) (assignment z p) := by
  intro b u r y z'
  let X := digitLabels a m (2*g)
  obtain ⟨ho,hr,hq⟩ := digits_eval_bounded hb hv j.isLt X _ z (assignment_digit z p)
  obtain ⟨h₁,h₂,h₃⟩ := reindex hb w j v X
  have he := term_eq q L A (gridLabels a m (2*g)) b M p C t (Nat.succ_pos (A^2))
    (assignment z p) (assignment_grid z p) (Expand.colOrder a) (explicitOrd hb w j v X)
    (explicitQuo hb w j v X) (explicitExt hb w j v X)
  have eo i r : eval (assignment z p) (explicitOrd hb w j v X i r) = u i r := by
    rw [h₁]; exact ho _ _
  have er i s : eval (assignment z p) (explicitQuo hb w j v X i s) = r i s := by
    rw [h₂]; exact hr _ _
  have eq i : eval (assignment z p) (explicitExt hb w j v X i) =
      externalForm w j.val v 0 (Expand.extPerm a i) z := by rw [h₃,hq]
  simp only [eo,er,eq] at he
  rw [gridVector,offset_eq]
  exact he

end ECSolve.FineDigits.Newton.Formula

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

theorem entry_grid_bounded {K : Type*} [CommRing K] (C : Inputs K a) {t : K}
    (hb : 2 < n) {ha : 0 < a} {h : Col a → ℕ} (hv : BoundedForms ha h w v)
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
  have he := gridVector_eq_bounded w j v r L A hb hv z p M (reorder C) t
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


end ECSolve.FineDigits.Signed

namespace ECSolve.FineDigits.Signed.Compress
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula Digits Polynomial
attribute [local instance] Pullback.colOrder
variable {A M g m D Y d n a : ℕ}
    (B : Presentation) (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms n a)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level A m) (hb : 2 < n) (s : ℕ) (V : (PowerSeries B.K)ˣ)
    (C : Inputs (PowerSeries B.K) a) (S : Finset (Word n a))
local notation "N₁" => Free.mass l (2*g) (levels L r)
local notation "b₁" => Expand.mult w j

theorem readOuter_eq_bounded {ha : 0 < a} {h : Col a → ℕ} (hv : BoundedForms ha h w v)
    (hA : 0 < A) (hY : Odd Y) (hy : Y ≤ (A^2+1)^g)
    (hc : M ≤ D*((A^2+1)^g)^2) (hs : 0 < s) :
    readOuter B w j r L l M (outer B w j v r L l hb s V C S M D) =
      ∑ z ∈ S, entry w j v r M A z (Flatten.mapBases (cut B.K M) C)
        (cut B.K M (PowerSeries.X^s * V.val)) := by
  let t := PowerSeries.X^s * V.val
  let t' := cut _ M (series B N₁ t)
  let G := ∑ z ∈ S, entry w j v r M A z (plain B N₁ M C) t'
  have ht : t.constantCoeff = 0 := by
    simp [t,zero_pow hs.ne']
  have ht' : t'^(M+1) = 0 := by
    apply Uniqueness.cut_nilpotent
    rw [series,PowerSeries.constantCoeff_mk,PowerSeries.coeff_zero_eq_constantCoeff,ht,map_zero]
  have he : cut _ M (outer B w j v r L l hb s V C S M D :
      PowerSeries (RingAt B N₁)) = (N₁ : J B N₁ M) * G := by
    rw [← cut_repr M ((N₁ : J B N₁ M) * G),cut_eq]
    intro i hi
    rw [Polynomial.coeff_coe]
    change (outer B w j v r L l hb s V C S M D).coeff (⟨i,hi⟩ : Fin (M+1)).val =
      jetCoeff B (N := N₁) (M := M) ⟨i,hi⟩ ((N₁ : J B N₁ M) * G)
    rw [outer_coeff]
    simp only [G,mul_sum,entry_grid_bounded w j v r L l _ hb hv _ ht' hA hY hy hc,map_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    by_cases hg : multiplier r b₁ L A M p = 0
    · simp [signWeight,hg]
    rw [batch,map_sum,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [poly_eq B w j v r L l hb s V C z p hp hg,← zsmul_eq_mul,← zsmul_eq_mul,map_zsmul]
    rfl
  have he' : jetDown B N₁ M t' = cut B.K M t :=
    congrArg (cut B.K M) (down_series B N₁ t)
  rw [readOuter,he,jet_exact B N₁ M (Free.mass_pos l _)]
  simp only [G,map_sum,entry_down,down_plain,he']
  rfl

end ECSolve.FineDigits.Signed.Compress
