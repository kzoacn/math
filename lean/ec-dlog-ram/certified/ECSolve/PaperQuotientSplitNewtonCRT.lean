import ECSolve.PaperQuotientSplitNewtonOuter
import ECSolve.PaperQuotientSplitTeichInterp

noncomputable section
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

def localBases (M : ℕ) (y : (RingAt B N₁)ˣ) (c : Coset m (2*g)) {ℓ : ℕ} (x : ZMod ℓ)
    (i : Newton.Slot (Col a) (Edge.labelCount a) (axes a m (2*g))) :=
  eval₂ (Int.castRingHom (ZMod ℓ)) x (reprPoly B N₁
    (nodeBases B N₁ M s V (lifted B N₁ M C) (gridVector w j v r L A hb c) y i))

def localSample (M D : ℕ) (y : (RingAt B N₁)ˣ) (ℓ : ℕ) (x : ZMod ℓ) :=
  ∑ c : Coset m (2*g), ∑ p ∈ points r L A D with Newton.Formula.residue p = c,
    (signWeight r b₁ L l M p:ZMod ℓ) *
      ∑ z ∈ S, ∏ i, localBases B w j v r L l hb s V C M y c x i ^
        Newton.power (limit n A m D) (assignment z p) i.2

theorem local_eq (M D : ℕ) (y : (RingAt B N₁)ˣ) (ℓ : ℕ) (x : ZMod ℓ) :
    localSample B w j v r L l hb s V C S M D y ℓ x =
      ((aux B w j v r L l hb s V C S M D y).map (Int.castRingHom (ZMod ℓ))).eval x := by
  rw [Polynomial.eval_map,← coe_eval₂RingHom,aux,map_sum,
    ← sum_fiberwise (points r L A D) Newton.Formula.residue]
  refine sum_congr rfl fun c _ => sum_congr rfl fun p hp => ?_
  obtain ⟨_,rfl⟩ := mem_filter.mp hp
  simp only [nodeBatch,nodePoly,map_sum,map_mul,map_prod,map_pow,
    coe_eval₂RingHom,eval₂_C,Int.coe_castRingHom,localBases]

def auxDegree (n a A m D g : ℕ) := exponentLimit n a A m D g * (B.degree-1)

def primes (D : ℕ) :=
  Scalar.primes (auxDegree B n a A m D g) (Nat.clog 2 (auxSize B w j r L l S D))

def atUnit (M D : ℕ) (y : (RingAt B N₁)ˣ) :=
  proj B N₁ (Teich.interpolate (auxDegree B n a A m D g)
    (primes B w j r L l S D) (localSample B w j v r L l hb s V C S M D y))

theorem atUnit_eq (M D : ℕ) (y : (RingAt B N₁)ˣ) :
    atUnit B w j v r L l hb s V C S M D y =
      (outer B w j v r L l hb s V C S M D).eval y.val := by
  obtain ⟨hd,hw⟩ := aux_bound B w j v r L l hb s V C S M D y
  rw [atUnit,primes,auxDegree,interpolate_poly _ _ _ (fun _ h => (Scalar.primes_spec h).1)
    (Scalar.primes_count _ _) (fun _ h => by have := (Scalar.primes_spec h).2.1; omega)
    hd (hw.trans (Nat.le_pow_clog (by decide) _))
    (fun ℓ _ => local_eq B w j v r L l hb s V C S M D y ℓ),aux_eval]

def unitOf (N : ℕ) (x : B.K) (hx : x ≠ 0) : (RingAt B N)ˣ :=
  Units.map (lift B N).toMonoidHom (Units.mk0 x hx)

def recoverOuter (M D : ℕ) {d₀ : ℕ} (η : Fin (d₀+1) → B.K) (hη : ∀ i, η i ≠ 0) :=
  Teich.interpolateAt B N₁ η fun i =>
    atUnit B w j v r L l hb s V C S M D (unitOf B N₁ (η i) (hη i))

theorem recoverOuter_eq (M D : ℕ) {d₀ : ℕ} (η : Fin (d₀+1) → B.K) (hη : ∀ i, η i ≠ 0)
    (hinj : Function.Injective η) (hd : heightLimit n M a A m g D ≤ d₀)
    (hs : s ≤ 5) (hA : 0 < A) :
    recoverOuter B w j v r L l hb s V C S M D η hη =
      outer B w j v r L l hb s V C S M D :=
  Teich.interpolateAt_eq B N₁ η hinj _ ((outer_bound B w j v r L l hb s V C S M D hs hA).trans hd)
    _ (fun i => atUnit_eq B w j v r L l hb s V C S M D (unitOf B N₁ (η i) (hη i)))


def readOuter (M : ℕ) (P : Polynomial (RingAt B N₁)) :=
  jetRecover B N₁ M (cut _ M (P : PowerSeries (RingAt B N₁)))

theorem readOuter_eq {ha : 0 < a} {h : Col a → ℕ} (hv : RepresentsAll ha h w v)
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
    simp only [G,mul_sum,entry_grid w j v r L l _ hb hv _ ht' hA hY hy hc,map_sum]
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
