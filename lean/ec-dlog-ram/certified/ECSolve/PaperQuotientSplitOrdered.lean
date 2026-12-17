import ECSolve.PaperQuotientSplitScaled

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
local notation "R₁" => Jet (RingAt B N₁) M

abbrev Inputs (K : Type*) [CommRing K] (a : ℕ) :=
  Joint.Bases K (Col a) (Edge.labelCount a)

def reorder {K : Type*} [CommRing K] (C : Inputs K a) : Inputs K a :=
  {C with c := C.c ∘ Expand.extPerm a}

def lifted (N M : ℕ) (C : Inputs (PowerSeries B.K) a) : Inputs (Jet (RingAt B N) M) a :=
  let f := unitJet B N M
  ⟨f C.g, f C.lam, f ∘ C.U, f ∘ C.x, fun i => f ∘ C.y i, f ∘ (reorder C).c⟩

theorem down_lifted (N M : ℕ) (C : Inputs (PowerSeries B.K) a) :
    Flatten.mapBases (jetDown B N M) (lifted B N M C) =
    reorder (Flatten.mapBases (cut B.K M) C) := by
  simp only [Flatten.mapBases,lifted,reorder,Function.comp_def,down_unit]

def entry {K : Type*} [CommRing K] (M A : ℕ) (z : Word n a) (C : Inputs K a) (t : K) :=
  let b := Expand.mult w j
  let U := fun i => ordinaryForm w j.val v (Expand.ordPerm w j i) z
  let Z := fun i => quotientForm w j.val v (Expand.quoPerm w j i) z
  scale b C U Z * amplitude r (fun i => argument (U i) C.U)
    (fun i => argument (Z i) C.U) b (A^2+1) M t *
    Joint.external C (fun i => externalForm w j.val v 0 i z)

theorem result_entry (X : Data r (Expand.mult w j) L l M D) (hb : 2 < n)
    {ha : 0 < a} {h : Col a → ℕ} (hv : RepresentsAll ha h w v)
    (z : Word n a) (C : Inputs (PowerSeries B.K) a) (t : PowerSeries B.K)
    (ht : t.constantCoeff = 0) (hA : 0 < A) (hY : Odd Y)
    (hy : Y ≤ (A^2+1)^g) (hc : M ≤ D*((A^2+1)^g)^2)
    (hP : ∀ i, ∀ p ∈ points r L A D, multiplier r (Expand.mult w j) L A M p ≠ 0 →
      proj B N₁ (X.P i p) = jetCoeff B i (signedValue (lifted B N₁ M C)
        (cut _ M (series B N₁ t)) (gridVector w j v r L A hb (residue p)) (assignment z p))) :
    result r (Expand.mult w j) L B l X =
      entry w j v r M A z (Flatten.mapBases (cut B.K M) C) (cut B.K M t) := by
  have he : jetDown B N₁ M (cut _ M (series B N₁ t)) = cut B.K M t :=
    congrArg (cut B.K M) (down_series B N₁ t)
  have ht' : (series B N₁ t).constantCoeff = 0 := by
    rw [series,PowerSeries.constantCoeff_mk,PowerSeries.coeff_zero_eq_constantCoeff,ht,map_zero]
  rw [vector_samples B l w j v r L X hb hv z _ _ (cut_nilpotent _ ht' M) hA hY hy hc hP,
    down_lifted,he,entry]
  simp only [reorder,scale,Function.comp_apply,Joint.external,Boxes.zp]
  rw [(Expand.extPerm a).prod_comp (fun i => (Flatten.mapBases (cut B.K M) C).c i ^
    externalForm w j.val v 0 i z)]
  congr 1
  exact map_prod (Units.coeHom (Jet B.K M)) (fun i => (Flatten.mapBases (cut B.K M) C).c i ^ externalForm w j.val v 0 i z) univ


theorem entry_sum {K : Type*} [CommRing K] (C : Inputs K a) {t : K}
    (ht : t^(M+1) = 0) (hl : C.lam.val = Boxes.jacobi M t)
    (hM : 0 < M) (hY : Odd Y) (A g : ℕ) (z : Word n a) :
    (∑ q : Fin (Edge.quotientCount w j.val) → Choice g, entry w j v q M A z C t) =
      (∏ i, Joint.ordinary M t C (ordinaryForm w j.val v i z)) *
      (∏ i, Joint.quotient ht C (Edge.multiplier w j.val i) (quotientForm w j.val v i z)) *
      Joint.external C (fun i => externalForm w j.val v 0 i z) := by
  unfold entry
  dsimp only
  rw [← sum_mul,← mul_sum,← factors _ _ _ _ ht hM hl
    (fun i => (Expand.mult_bounds hY j i).1) (A^2+1) g]
  simp_rw [Expand.mult_reindex]
  rw [(Expand.ordPerm w j).prod_comp (fun i => Joint.ordinary M t C (ordinaryForm w j.val v i z)),
    (Expand.quoPerm w j).prod_comp (fun i => Joint.quotient ht C
      (Edge.multiplier w j.val i) (quotientForm w j.val v i z))]
  rfl

open Expand
variable (T : Family.Data (Col a) B.K) (c : Edge.Label a → B.Kˣ) (ε : Degree.Signs a)
  (u : Word n a)

theorem ordered_branch (hY : Odd Y) (hM : 0 < M) (A g : ℕ) :
    let t := ((T.path ε).main (T.seed ε)).t
    let C := branchBases (T.path ε) (T.seed ε) c
    cut B.K M ((heightPrefix T c w v u).2 ε) =
      ∑ i : Fin a, ∑ j : Edge.Step w, ∑ z ∈ box u i,
        ∑ r : Fin (Edge.quotientCount w j.val) → Choice g,
          entry w j v r M A z (Flatten.mapBases (cut B.K M) C) (cut B.K M t) := by
  intro t C
  rw [branch_amplitude T c ε w v u hY hM (A^2+1) g]
  have ht := ((T.path ε).main (T.seed ε)).ht
  have hl := path_lam (T.path ε) (T.seed ε) (liftUnits c ∘ Edge.label a)
  have h₀ := Uniqueness.cut_nilpotent t ht M
  have h₁ := Flatten.cut_lam ht C hl M
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
  rw [entry_sum _ _ _ _ h₀ h₁ hM hY,
    factors _ _ _ _ h₀ hM h₁ (fun i => (Edge.multiplier_bounds hY j.isLt i).1) (A^2+1) g]

end ECSolve.FineDigits.Signed
