import ECSolve.PaperUniformizerLiftPoints
import ECSolve.PaperSphereCalls
import ECSolve.PaperUniformizerLiftTable
import ECSolve.PaperQuotientSplitSolveSet


namespace ECSolve.FineDigits.SphereOuter
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula Digits Signed Signed.Compress
attribute [local instance] Pullback.colOrder
variable {A g m Y d a d₀ : ℕ}
    (B : Presentation) (w : Word Y d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level A m) (R lo hi J : ℕ)

local instance decAdmissible (A : ℕ) (c : Coset m (2*g)) : Decidable (admissible w j r L A c) := by
  unfold admissible
  infer_instance

def sample (M D : ℕ) (bases : Coset m (2*g) → ∀ ℓ, ZMod ℓ → SlotsFor a m g → ZMod ℓ)
    (ℓ : ℕ) (x : ZMod ℓ) : ZMod ℓ :=
  if h : ℓ.Prime then
    letI : Fact ℓ.Prime := ⟨h⟩
    ∑ c : Coset m (2*g),
      -- The separate RAM.reductionCharge pays for filling these slots.
      let cache := Setup.byOrder (RAM.addresses a (axes a m (2*g))) fun z =>
        (⟨bases c ℓ x z,0⟩ : TraceRead.Run _)
      let b := cache.val
      if admissible w j r L A c ∧ ∀ i, b i ≠ 0 then
        ∑ σ ∈ choices w j r, (∏ i, polarity (σ i) : ℤ) *
          SphereGrid.shared w j r L l σ c M D R lo hi J (RAM.addresses a (axes a m (2*g))) b
      else 0
  else 0

def maxCoeff (l : Level A m) := univ.sup fun i => (l.weight i).natAbs

theorem coeff_bound {g : ℕ} (p : Point m g) : (Grid.coeff l p).natAbs ≤ maxCoeff l ^ g := by
  induction g with
  | zero => simp [Grid.coeff]
  | succ g ih =>
    rw [Grid.coeff,Int.natAbs_mul,pow_succ']
    exact Nat.mul_le_mul (le_sup (f:=fun i => (l.weight i).natAbs) (mem_univ _)) (ih _)

local notation "N₁" => Free.mass l (2*g) (levels L r)
def size (a D : ℕ) :=
  let n := Sphere.alphabet R a
  (2*(rad A m (Signed.radius A m D)+1))^((2*(2*g)+1)*m) * (maxCoeff l ^ (2*g) *
    (n^a * (B.degree*(RAM.parameters B N₁).1)^exponentLimit n a A m D g))

theorem size_bound (a D : ℕ) :
    auxSize B w j r L l (Sphere.shell R a lo hi J) D ≤ size B w j r L l R a D := by
  unfold size
  rw [RAM.parameters_eq B N₁ (Free.mass_pos _ _)]
  refine Nat.mul_le_mul (Grid.card _) (Nat.mul_le_mul ?_ (Nat.mul_le_mul_right _ ?_))
  · exact Finset.sup_le fun p _ => coeff_bound l p
  · simpa [Word,Fintype.card_fun] using card_le_univ (Sphere.shell R a lo hi J)

variable (v : Pullback.Forms (Sphere.alphabet R a) a) (hb : 2 < Sphere.alphabet R a)
    (s : ℕ) (V : (PowerSeries B.K)ˣ) (C : Inputs (PowerSeries B.K) a)
    (M D : ℕ) (y : (RingAt B (Free.mass l (2*g) (levels L r)))ˣ)
    (bases : Coset m (2*g) → ∀ ℓ, ZMod ℓ → SlotsFor a m g → ZMod ℓ)

theorem sample_eq (hA : 0 < A) (hJ : J ≤ Sphere.radius R a)
    (he : ∀ (c : Coset m (2*g)) (ℓ : ℕ) (x : ZMod ℓ), bases c ℓ x = localBases B w j v r L l hb s V C M y c (ℓ:=ℓ) x)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (x : ZMod ℓ) :
    sample w j r L l R lo hi J M D bases ℓ x =
      localSample B w j v r L l hb s V C (Sphere.shell R a lo hi J) M D y ℓ x := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  rw [sample,dite_eq_left hℓ,localSample]
  refine sum_congr rfl fun c _ => ?_
  dsimp only
  simp only [Setup.byOrder_val,he]
  refine Eq.trans ?_ (separated_eq w j r L l (Sphere.shell R a lo hi J) M D c
    (localBases B w j v r L l hb s V C M y c (ℓ:=ℓ) x))
  simp only [separated_domain w j r L l _ _ M D _ hA,
    SphereGrid.shared_eq, SphereGrid.compute_eq w j r L l _ c M D R lo hi J _ _ hJ]
  split <;> simp_all only

noncomputable def atNode :=
  proj B N₁ (Teich.interpolate (auxDegree B (Sphere.alphabet R a) a A m D g)
    (Scalar.primes (auxDegree B (Sphere.alphabet R a) a A m D g)
      (Nat.clog 2 (size B w j r L l R a D)))
    (sample w j r L l R lo hi J M D bases))

theorem atNode_eq (hA : 0 < A) (hJ : J ≤ Sphere.radius R a)
    (he : ∀ (c : Coset m (2*g)) (ℓ : ℕ) (x : ZMod ℓ), bases c ℓ x = localBases B w j v r L l hb s V C M y c (ℓ:=ℓ) x) :
    atNode B w j r L l R lo hi J M D bases =
      atUnit B w j v r L l hb s V C (Sphere.shell R a lo hi J) M D y := by
  obtain ⟨hd,hw⟩ := aux_bound B w j v r L l hb s V C (Sphere.shell R a lo hi J) M D y
  rw [atUnit_eq,atNode,auxDegree,interpolate_poly _ _ _ (fun _ h => (Scalar.primes_spec h).1)
    (Scalar.primes_count _ _) (fun _ h => by have := (Scalar.primes_spec h).2.1; omega)
    hd ((hw.trans (size_bound B w j r L l R lo hi J a D)).trans (Nat.le_pow_clog (by decide) _))
    (fun ℓ h x => (sample_eq B w j r L l R lo hi J v hb s V C M D y bases hA hJ he ℓ
      (Scalar.primes_spec h).1 x).trans (local_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ℓ x)),aux_eval]


variable (η : Fin (d₀+1) → B.K) (hη : ∀ i, η i ≠ 0)
    (data : Fin (d₀+1) → Coset m (2*g) → ∀ ℓ, ZMod ℓ → SlotsFor a m g → ZMod ℓ)

noncomputable def recover :=
  Teich.interpolateAt B N₁ η fun i => atNode B w j r L l R lo hi J M D (data i)

theorem recover_eq (hA : 0 < A) (hJ : J ≤ Sphere.radius R a)
    (he : ∀ i c ℓ x, data i c ℓ x = localBases B w j v r L l hb s V C M
      (unitOf B N₁ (η i) (hη i)) c x) :
    recover B w j r L l R lo hi J M D η data =
      recoverOuter B w j v r L l hb s V C (Sphere.shell R a lo hi J) M D η hη := by
  unfold recover recoverOuter
  exact congrArg (Teich.interpolateAt B N₁ η)
    (funext fun i => atNode_eq B w j r L l R lo hi J v hb s V C M D _ (data i) hA hJ (he i))

end ECSolve.FineDigits.SphereOuter
