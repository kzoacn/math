import ECIdentity.MixedRecovery
import ECIdentity.NodalPrimes
import ECIdentity.TateChange

/-!
# The split fibres of the encoded auxiliary family

We lift each of the two nodal ordinate roots to the full power-series
ring, using the unit vertical derivative. Both the common denominator and
the difference of the two roots are units. The same two lifts are used
at every precision. The map on the finite jet is the composite of full
open-ring evaluation and the canonical truncation.

The family also supplies the input constants of the Tate change and
the linear coefficient of its parameter. No theta identity is assumed
or proved in this construction.
-/

noncomputable section

namespace ECIdentity.SplitFibre

open JetHeight JetSpecialize Reassembly MixedRecovery
open Uniqueness (cut)
open Flatten (Jet)
open PowerSeries (constantCoeff)

variable {ι γ μ ν : Type*}

section Frames

def centers (p : ι → ℕ) (i : ι) : ℤ := (p i : ℤ) * ((p i : ℤ)-1)

def curve (ℓ : ℕ) (x : Var ι → Polynomial ℤ) : WeierstrassCurve (PowerSeries (ZMod ℓ)) :=
  ⟨jetMap ℓ (x .a₁), jetMap ℓ (x .a₂), jetMap ℓ (x .a₃), jetMap ℓ (x .a₄), jetMap ℓ (x .a₆)⟩

def abscissa (ℓ : ℕ) (x : Var ι → Polynomial ℤ) (i : ι) : PowerSeries (ZMod ℓ) :=
  jetMap ℓ (x (.x i))

theorem curve_assignment (ℓ : ℕ) (x : Var ι → Polynomial ℤ) (y : ι → PowerSeries (ZMod ℓ)) :
    assignments (curve ℓ x) (abscissa ℓ x) y = replaceY (jetMap ℓ ∘ x) y := by
  funext v
  cases v <;> rfl

variable [Fintype ι] [LinearOrder ι]

/-- The two full series above each abscissa. This object is independent
of the desired precision and of all point indices in the sum. -/
structure Split (ℓ : ℕ) (x : Var ι → Polynomial ℤ) where
  y : ι → Bool → PowerSeries (ZMod ℓ)
  hpt : ∀ i t, (curve ℓ x).toAffine.Equation (abscissa ℓ x i) (y i t)
  hD : IsUnit (D (curve ℓ x) (abscissa ℓ x))
  hy : ∀ i, IsUnit (constantCoeff (y i true) - constantCoeff (y i false))

namespace Split

variable {ℓ : ℕ} {x : Var ι → Polynomial ℤ}

def full (P : Split ℓ x) (ε : ι → Bool) :
    Fibre (replaceY (jetMap ℓ ∘ x) (fun i => P.y i (ε i))) where
  φ := atOpenPoints (curve ℓ x) (abscissa ℓ x) (fun i => P.y i (ε i))
    (fun i => P.hpt i (ε i)) P.hD
  restrict := by
    rw [← curve_assignment]
    exact JetQuotient.specialize_ground _ _ _ _ _

def finite (P : Split ℓ x) (K : ℕ) (ε : ι → Bool) :
    Fibre (cut (ZMod ℓ) K ∘ replaceY (jetMap ℓ ∘ x) (fun i => P.y i (ε i))) where
  φ := (cut (ZMod ℓ) K).comp (P.full ε).φ
  restrict := by
    rw [RingHom.comp_assoc, (P.full ε).restrict]
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply, subst_map]

def frame (P : Split ℓ x) (M : Mixed ι γ μ ν) (K : ℕ) : Mixed.Frame M K ℓ x where
  y := P.y
  hy := P.hy
  fib := P.finite K

theorem frame_apply (P : Split ℓ x) (M : Mixed ι γ μ ν) (K : ℕ) (ε : ι → Bool)
    (f : OpenRing ι) :
    ((P.frame M K).fib ε).φ f = cut (ZMod ℓ) K
      (atOpenPoints (curve ℓ x) (abscissa ℓ x) (fun i => P.y i (ε i))
        (fun i => P.hpt i (ε i)) P.hD f) := rfl

end Split
end Frames

section Hensel

open PowerSeries Finset

variable {R : Type*} [CommRing R]

/-- In the product A*Y only A₀ multiplies the unknown next coefficient of Y. -/
theorem product_step (A Y : R⟦X⟧) (k : ℕ) :
    coeff (k+1) (A*Y) =
      coeff 0 A * coeff (k+1) Y +
      ∑ j : Fin (k+1), coeff (j.val+1) A * coeff (k-j.val) Y := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i A * coeff j Y), sum_range_succ', Finset.sum_range]
  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]

/-- Scalar recurrence for Y²+A*Y=B. The initial value is r and
u is the inverse of 2r+A₀. The two coefficient series may vary freely. -/
def rootCoeff (A B : R⟦X⟧) (r u : R) : ℕ → R
  | 0 => r
  | k+1 => u * (coeff (k+1) B -
      (∑ j : Fin (k+1), coeff (j.val+1) A * rootCoeff A B r u (k-j.val)) -
       ∑ j : Fin k, rootCoeff A B r u (j.val+1) * rootCoeff A B r u (k-j.val))

theorem rootCoeff_spec (A B : R⟦X⟧) (r u : R)
    (hr : r^2 + constantCoeff A * r = constantCoeff B)
    (hu : (2*r + constantCoeff A)*u = 1) :
    let Y := PowerSeries.mk (rootCoeff A B r u)
    constantCoeff Y = r ∧ Y^2 + A*Y = B := by
  intro Y
  have h0 : coeff 0 Y = r := by rw [show Y = _ by rfl, coeff_mk, rootCoeff]
  refine ⟨(coeff_zero_eq_constantCoeff_apply _).symm.trans h0, ?_⟩
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff] at h0 ⊢
    rw [map_add, map_pow, map_mul, h0, hr]
  | succ k =>
    rw [map_add, JetHeight.coeff_square, product_step, h0, coeff_zero_eq_constantCoeff_apply A]
    have hn : (2*r + constantCoeff A)*coeff (k+1) Y = coeff (k+1) B -
        (∑ j : Fin (k+1), coeff (j.val+1) A * coeff (k-j.val) Y) -
        ∑ j : Fin k, coeff (j.val+1) Y * coeff (k-j.val) Y := by
      simp only [Y, coeff_mk]
      rw [rootCoeff, ← mul_assoc, hu, one_mul]
    linear_combination hn

/-- Simple quadratic roots lift uniquely over any commutative ring.
The uniqueness proof uses the invertible second factor of the difference. -/
theorem simple_root (A B : R⟦X⟧) (r : R)
    (hr : r^2 + constantCoeff A * r = constantCoeff B)
    (hu : IsUnit (2*r + constantCoeff A)) :
    ∃! Y : R⟦X⟧, constantCoeff Y = r ∧ Y^2 + A*Y = B := by
  obtain ⟨u, hui⟩ := isUnit_iff_exists_inv.mp hu
  let Y := PowerSeries.mk (rootCoeff A B r u)
  have hY : constantCoeff Y = r ∧ Y^2 + A*Y = B := rootCoeff_spec A B r u hr hui
  refine ⟨Y, hY, ?_⟩
  rintro Z ⟨hz, he⟩
  have hs : IsUnit (Z+Y+A) := by
    rw [isUnit_iff_constantCoeff, map_add, map_add, hz, hY.1, ← two_mul]
    exact hu
  apply hs.mul_left_cancel
  linear_combination he - hY.2

/-- Apply the quadratic result to an arbitrary long Weierstrass family.
No assumption is made on the characteristic or on the generic discriminant. -/
theorem weierstrass_lift (W : WeierstrassCurve (R⟦X⟧)) (x : R⟦X⟧) (r : R)
    (hr : (W.map constantCoeff).toAffine.Equation (constantCoeff x) r)
    (hu : IsUnit (JetHeight.Z (W.map constantCoeff) (constantCoeff x) r)) :
    ∃! Y : R⟦X⟧, constantCoeff Y = r ∧ W.toAffine.Equation x Y := by
  have hA : constantCoeff (L W x) = L (W.map constantCoeff) (constantCoeff x) := by
    simp [L]
  have hB : constantCoeff (N W x) = N (W.map constantCoeff) (constantCoeff x) := by
    simp [N]
  rw [root_iff] at hr
  simp only [root_iff]
  exact simple_root _ _ r (by rw [hA, hB]; exact hr) (by rw [hA]; exact hu)

end Hensel

section Initial

def seed {R : Type*} [CommRing R] (c : R) (positive : Bool) : R :=
  if positive then c*(c-1)^2 else -(c*(c-1))-c*(c-1)^2

def nodal (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨1,0,0,0,0⟩

theorem seed_point {R : Type*} [CommRing R] (c : R) (t : Bool) :
    (nodal R).toAffine.Equation (c*(c-1)) (seed c t) := by
  rw [root_iff]
  cases t <;> simp [seed, nodal, L, N] <;> ring

theorem seed_difference {R : Type*} [CommRing R] (c : R) :
    seed c true - seed c false = c*(c-1)*(2*c-1) := by
  simp [seed]
  ring

theorem seed_vertical {R : Type*} [CommRing R] (c : R) (t : Bool) :
    Z (nodal R) (c*(c-1)) (seed c t) = if t then c*(c-1)*(2*c-1) else -(c*(c-1)*(2*c-1)) := by
  cases t <;> simp [Z, nodal, seed, L] <;> ring

theorem centers_cast (p : ι → ℕ) (i : ι) (ℓ : ℕ) :
    (centers p i : ZMod ℓ) = (p i : ZMod ℓ)*((p i : ZMod ℓ)-1) := by
  simp only [centers, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_one]

theorem jet_coeff (ℓ : ℕ) (p : Polynomial ℤ) (n : ℕ) :
    PowerSeries.coeff n (jetMap ℓ p) = (p.coeff n : ZMod ℓ) := by
  rw [jetMap_apply, Polynomial.coeff_coe, Polynomial.coeff_map]
  rfl

theorem jet_zero (ℓ : ℕ) (p : Polynomial ℤ) :
    constantCoeff (jetMap ℓ p) = (p.coeff 0 : ZMod ℓ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, jet_coeff]

variable {F : Type*} [Field F]

theorem curve_start (E : Encoding F) (p : ι → ℕ) (a : Var ι → F) (ℓ : ℕ) :
    (curve ℓ (E.family (centers p) a)).map constantCoeff = nodal (ZMod ℓ) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₆,_,_⟩ := E.family_start (centers p) a
  ext <;> simp only [curve, WeierstrassCurve.map, jet_zero, h₁, h₂, h₃, h₄, h₆,
    Int.cast_one, Int.cast_zero, nodal]

theorem abscissa_start (E : Encoding F) (p : ι → ℕ) (a : Var ι → F) (ℓ : ℕ) (i : ι) :
    constantCoeff (abscissa ℓ (E.family (centers p) a) i) = (centers p i : ZMod ℓ) := by
  rw [abscissa, jet_zero, Encoding.family, Encoding.lift_zero]

theorem sixth_linear (E : Encoding F) (p : ι → ℕ) (a : Var ι → F) (ℓ : ℕ) :
    PowerSeries.coeff 1 (curve ℓ (E.family (centers p) a)).a₆ = 1 := by
  change PowerSeries.coeff 1 (jetMap ℓ (E.sixth _)) = _
  rw [jet_coeff, (E.sixth_start _).2, Int.cast_one]

/-- The very same input series provide a Tate change family. -/
def familyTate (E : Encoding F) (p : ι → ℕ) (a : Var ι → F) (ℓ : ℕ) :
    TateChange.Family (ZMod ℓ) := by
  let W := curve ℓ (E.family (centers p) a)
  have h : W.map constantCoeff = nodal (ZMod ℓ) := curve_start E p a ℓ
  exact ⟨W.a₁, W.a₂, W.a₃, W.a₄, W.a₆,
    congrArg WeierstrassCurve.a₁ h, congrArg WeierstrassCurve.a₂ h,
    congrArg WeierstrassCurve.a₃ h, congrArg WeierstrassCurve.a₄ h,
    congrArg WeierstrassCurve.a₆ h⟩

theorem familyTate_curve (E : Encoding F) (p : ι → ℕ) (a : Var ι → F) (ℓ : ℕ) :
    let w := familyTate E p a ℓ
    (⟨w.a1,w.a2,w.a3,w.a4,w.a6⟩ : WeierstrassCurve _) = curve ℓ (E.family (centers p) a) := rfl

def tateT (E : Encoding F) (p : ι → ℕ) (a : Var ι → F) (ℓ : ℕ) :=
  TateChange.parameters (familyTate E p a ℓ) .t

theorem tateT_zero (E : Encoding F) (p : ι → ℕ) (a : Var ι → F) (ℓ : ℕ) :
    constantCoeff (tateT E p a ℓ) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact congrFun (TateChange.parameters_base (familyTate E p a ℓ)) .t

theorem tateT_linear (E : Encoding F) (p : ι → ℕ) (a : Var ι → F) (ℓ : ℕ) :
    PowerSeries.coeff 1 (tateT E p a ℓ) = -1 := by
  rw [tateT, TateChange.t_linear]
  exact congrArg Neg.neg (sixth_linear E p a ℓ)

theorem cut_tateT (E : Encoding F) (p : ι → ℕ) (a : Var ι → F)
    (ℓ : ℕ) (hp : ℓ.Prime) (K : ℕ) (hK : 1 ≤ K) :
    cut (ZMod ℓ) K (tateT E p a ℓ) ≠ 0 ∧ (cut (ZMod ℓ) K (tateT E p a ℓ))^(K+1) = 0 := by
  letI : Fact ℓ.Prime := ⟨hp⟩
  have hn : PowerSeries.coeff 1 (tateT E p a ℓ) ≠ 0 := by
    rw [tateT_linear]
    exact neg_ne_zero.mpr one_ne_zero
  exact ⟨Flatten.cut_parameter_ne_zero _ hK hn, Uniqueness.cut_nilpotent _ (tateT_zero E p a ℓ) K⟩

end Initial

section Family

variable {F : Type*} [Field F]
variable (E : Encoding F) (p : ι → ℕ) (a : Var ι → F) (ℓ : ℕ) (hp : ℓ.Prime)
variable (h0 : ∀ i, (centers p i : ZMod ℓ) ≠ 0)
variable (hh : ∀ i, 2*(p i : ZMod ℓ)-1 ≠ 0)
variable (hd : Function.Injective (fun i => (centers p i : ZMod ℓ)))

include hp h0 hh in
theorem family_simple (i : ι) :
    IsUnit ((p i : ZMod ℓ)*((p i : ZMod ℓ)-1)*(2*(p i : ZMod ℓ)-1)) := by
  letI : Fact ℓ.Prime := ⟨hp⟩
  rw [← centers_cast]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (h0 i) (hh i))

include hp h0 hh in
theorem family_lift (i : ι) (t : Bool) :
    ∃! Y : PowerSeries (ZMod ℓ),
      constantCoeff Y = seed (p i : ZMod ℓ) t ∧
      (curve ℓ (E.family (centers p) a)).toAffine.Equation
        (abscissa ℓ (E.family (centers p) a) i) Y := by
  apply weierstrass_lift
  · rw [curve_start, abscissa_start, centers_cast]
    exact seed_point _ _
  · rw [curve_start, abscissa_start, centers_cast, seed_vertical]
    have h := family_simple p ℓ hp h0 hh i
    split
    · exact h
    · exact h.neg

def familyY (i : ι) (t : Bool) : PowerSeries (ZMod ℓ) :=
  Classical.choose (family_lift E p a ℓ hp h0 hh i t).exists

theorem familyY_start (i : ι) (t : Bool) :
    constantCoeff (familyY E p a ℓ hp h0 hh i t) = seed (p i : ZMod ℓ) t :=
  (Classical.choose_spec (family_lift E p a ℓ hp h0 hh i t).exists).1

theorem familyY_equation (i : ι) (t : Bool) :
    (curve ℓ (E.family (centers p) a)).toAffine.Equation
      (abscissa ℓ (E.family (centers p) a) i) (familyY E p a ℓ hp h0 hh i t) :=
  (Classical.choose_spec (family_lift E p a ℓ hp h0 hh i t).exists).2

theorem familyY_simple (i : ι) (t : Bool) :
    IsUnit (Z (curve ℓ (E.family (centers p) a))
      (abscissa ℓ (E.family (centers p) a) i) (familyY E p a ℓ hp h0 hh i t)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_Z, curve_start, abscissa_start,
    centers_cast, familyY_start, seed_vertical]
  have h := family_simple p ℓ hp h0 hh i
  split
  · exact h
  · exact h.neg

theorem familyY_gap (i : ι) :
    IsUnit (constantCoeff (familyY E p a ℓ hp h0 hh i true) -
      constantCoeff (familyY E p a ℓ hp h0 hh i false)) := by
  rw [familyY_start, familyY_start, seed_difference]
  exact family_simple p ℓ hp h0 hh i

variable [Fintype ι] [LinearOrder ι]

include hp h0 hh hd in
theorem family_D_unit :
    IsUnit (D (curve ℓ (E.family (centers p) a)) (abscissa ℓ (E.family (centers p) a))) := by
  letI : Fact ℓ.Prime := ⟨hp⟩
  rw [unit_D_iff _ _ (fun i => familyY E p a ℓ hp h0 hh i true)
    (fun i => familyY_equation E p a ℓ hp h0 hh i true)]
  refine ⟨fun i => familyY_simple E p a ℓ hp h0 hh i true, ?_⟩
  intro i j hij
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, abscissa_start, abscissa_start]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hd.ne hij.ne.symm))

/-- All sign choices evaluate in the same open family before any truncation. -/
def familySplit : Split ℓ (E.family (centers p) a) where
  y := familyY E p a ℓ hp h0 hh
  hpt := familyY_equation E p a ℓ hp h0 hh
  hD := family_D_unit E p a ℓ hp h0 hh hd
  hy := familyY_gap E p a ℓ hp h0 hh

theorem familySplit_start (i : ι) (t : Bool) :
    constantCoeff ((familySplit E p a ℓ hp h0 hh hd).y i t) = seed (p i : ZMod ℓ) t :=
  familyY_start E p a ℓ hp h0 hh i t

/-- For the bounded distinct primes in NodalPrimes it suffices to test
the common lower threshold on the auxiliary prime. -/
def primeSplit (s : NodalPrimes.Seeds ι) (hℓ : NodalPrimes.floorBound ι < ℓ) :
    Split ℓ (E.family s.centers a) :=
  familySplit E s.seed a ℓ hp (s.good hℓ).1 (s.good hℓ).2.1 (s.good hℓ).2.2

theorem primeSplit_start (s : NodalPrimes.Seeds ι) (hℓ : NodalPrimes.floorBound ι < ℓ)
    (i : ι) (t : Bool) :
    constantCoeff ((primeSplit E a ℓ hp s hℓ).y i t) = seed (s.seed i : ZMod ℓ) t :=
  familyY_start E s.seed a ℓ hp (s.good hℓ).1 (s.good hℓ).2.1 i t

end Family

section Naturality

variable {A B : Type*} [CommRing A] [CommRing B]

theorem map_point (σ : A →+* B) (W : WeierstrassCurve A) (x y : A)
    (h : W.toAffine.Equation x y) :
    (W.map σ).toAffine.Equation (σ x) (σ y) := by
  rw [root_iff] at h ⊢
  simpa only [N, L, WeierstrassCurve.map, map_add, map_pow, map_mul] using congrArg σ h

theorem map_assignment (σ : A →+* B) (W : WeierstrassCurve A) (x y : ι → A) :
    σ ∘ assignments W x y = assignments (W.map σ) (σ ∘ x) (σ ∘ y) := by
  funext v
  cases v <;> rfl

variable [Fintype ι] [LinearOrder ι]

/-- Restriction to the polynomial variables determines a map on the
localization, since it determines the map on the quotient. -/
theorem open_ext {f g : OpenRing ι →+* A}
    (h : f.comp (JetQuotient.includeGround ι) = g.comp (JetQuotient.includeGround ι)) :
    f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator ι))
  apply Ideal.Quotient.ringHom_ext
  exact h

theorem fibre_unique {x : Var ι → A} (p q : Fibre x) : p.φ = q.φ :=
  open_ext (p.restrict.trans q.restrict.symm)

theorem map_D_unit (σ : A →+* B) (W : WeierstrassCurve A) (x : ι → A)
    (hd : IsUnit (D W x)) : IsUnit (D (W.map σ) (σ ∘ x)) := by
  rw [← map_D]
  exact hd.map σ

/-- Full naturality of open-ring evaluation, for arbitrary base change. -/
theorem map_open (σ : A →+* B) (W : WeierstrassCurve A) (x y : ι → A)
    (hpt : ∀ i, W.toAffine.Equation (x i) (y i)) (hd : IsUnit (D W x)) :
    σ.comp (atOpenPoints W x y hpt hd) =
      atOpenPoints (W.map σ) (σ ∘ x) (σ ∘ y)
        (fun i => map_point σ W _ _ (hpt i)) (map_D_unit σ W x hd) := by
  apply open_ext
  rw [RingHom.comp_assoc, JetQuotient.specialize_ground, JetQuotient.specialize_ground]
  apply RingHom.ext
  intro p
  change σ (subst (assignments W x y) p) = subst (assignments (W.map σ) (σ ∘ x) (σ ∘ y)) p
  rw [subst_map, map_assignment]

namespace Split

variable {ℓ : ℕ} {x : Var ι → Polynomial ℤ}

theorem frame_hom (P : Split ℓ x) (M : Mixed ι γ μ ν) (K : ℕ) (ε : ι → Bool) :
    ((P.frame M K).fib ε).φ = (cut (ZMod ℓ) K).comp (P.full ε).φ := rfl

/-- Cutting the full answer is identical to specializing directly at
the points of the actual quotient ring Jet. -/
theorem frame_atPoints (P : Split ℓ x) (M : Mixed ι γ μ ν) (K : ℕ) (ε : ι → Bool) :
    let σ := cut (ZMod ℓ) K
    ((P.frame M K).fib ε).φ =
      atOpenPoints ((curve ℓ x).map σ) (σ ∘ abscissa ℓ x)
        (fun i => σ (P.y i (ε i)))
        (fun i => map_point σ _ _ _ (P.hpt i (ε i)))
        (map_D_unit σ _ _ P.hD) :=
  map_open _ (curve ℓ x) (abscissa ℓ x) (fun i => P.y i (ε i))
    (fun i => P.hpt i (ε i)) P.hD

theorem frame_delta (P : Split ℓ x) (M : Mixed ι γ μ ν) (K : ℕ) (ε : ι → Bool) :
    ((P.frame M K).fib ε).φ (JetQuotient.delta ι) =
      cut (ZMod ℓ) K (D (curve ℓ x) (abscissa ℓ x)) := by
  rw [frame_apply, JetQuotient.specialize_delta]

theorem frame_sum [Fintype μ] [Fintype ν] {ρ : Type*}
    (P : Split ℓ x) (M : Mixed ι γ μ ν) (K : ℕ) (ε : ι → Bool)
    (r : Finset ρ) (c : ρ → Polynomial ℤ) (p : γ → ρ → ℕ) :
    M.sumAt ((P.frame M K).fib ε) r (cut (ZMod ℓ) K ∘ jetMap ℓ ∘ c) p =
      cut (ZMod ℓ) K (M.sumAt (P.full ε) r (jetMap ℓ ∘ c) p) := by
  simp only [Mixed.sumAt, frame_hom, RingHom.comp_apply, Function.comp_apply, map_sum,
    map_mul, map_pow, map_prod]

end Split
end Naturality

section Roots

variable {R A : Type*} [CommRing A]

theorem opposite {W : WeierstrassCurve A} {x y z : A} (hy : W.toAffine.Equation x y)
    (hz : W.toAffine.Equation x z) (hu : IsUnit (y-z)) :
    z = -y - L W x := by
  rw [root_iff] at hy hz
  apply hu.mul_left_cancel
  linear_combination hy - hz

theorem split_equation {W : WeierstrassCurve A} {x y z : A}
    (hy : W.toAffine.Equation x y) (hz : W.toAffine.Equation x z)
    (hu : IsUnit (y-z)) (u : A) :
    W.toAffine.Equation x u ↔ (u-y)*(u-z) = 0 := by
  have ho := opposite hy hz hu
  rw [root_iff] at hy ⊢
  rw [ho, ← hy, ← sub_eq_zero, show u^2 + L W x*u - (y^2+L W x*y) =
    (u-y)*(u-(-y-L W x)) by ring]

variable [Field R]

/-- In a quotient of a power series ring over a field, one of the
differences to the two roots is a unit. This rules out additional
roots arising from the nilpotent elements of a finite jet. -/
theorem one_unit (σ : PowerSeries R →+* A) (hs : Function.Surjective σ)
    {y z : PowerSeries R} (hyz : IsUnit (constantCoeff y - constantCoeff z)) (u : A) :
    IsUnit (u - σ y) ∨ IsUnit (u - σ z) := by
  obtain ⟨t, rfl⟩ := hs u
  rw [← map_sub, ← map_sub]
  by_cases h : constantCoeff t = constantCoeff y
  · right
    apply IsUnit.map σ
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, h]
    exact hyz
  · left
    apply IsUnit.map σ
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, isUnit_iff_ne_zero, sub_ne_zero]
    exact h

theorem quotient_roots (σ : PowerSeries R →+* A) (hs : Function.Surjective σ)
    {W : WeierstrassCurve (PowerSeries R)} {x y z : PowerSeries R}
    (hy : W.toAffine.Equation x y) (hz : W.toAffine.Equation x z)
    (hyz : IsUnit (constantCoeff y - constantCoeff z)) (u : A) :
    (W.map σ).toAffine.Equation (σ x) u ↔ u = σ y ∨ u = σ z := by
  have hgap : IsUnit (σ y - σ z) := by
    rw [← map_sub]
    apply IsUnit.map σ
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub]
    exact hyz
  rw [split_equation (map_point σ W x y hy) (map_point σ W x z hz) hgap]
  constructor
  · intro h
    rcases one_unit σ hs hyz u with h₁ | h₂
    · exact Or.inr (sub_eq_zero.mp (h₁.mul_left_cancel (h.trans (mul_zero _).symm)))
    · exact Or.inl (sub_eq_zero.mp (h₂.mul_right_cancel (h.trans (zero_mul _).symm)))
  · rintro (rfl|rfl) <;> simp

theorem two_labels {B : Type*} (u : B) (y : Bool → B) (hne : y true ≠ y false) :
    (u = y true ∨ u = y false) ↔ ∃! b, u = y b := by
  constructor
  · rintro (rfl|rfl)
    · refine ⟨true, rfl, ?_⟩
      intro b hb
      cases b
      · exact (hne hb).elim
      · rfl
    · refine ⟨false, rfl, ?_⟩
      intro b hb
      cases b
      · rfl
      · exact (hne hb.symm).elim
  · rintro ⟨b, h, _⟩
    cases b
    · exact Or.inr h
    · exact Or.inl h

namespace Split

variable [Fintype ι] [LinearOrder ι] {ℓ : ℕ} {x : Var ι → Polynomial ℤ}

theorem gap (P : Split ℓ x) (i : ι) : IsUnit (P.y i true - P.y i false) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub]
  exact P.hy i

theorem other_root (P : Split ℓ x) (i : ι) :
    P.y i false = -P.y i true - L (curve ℓ x) (abscissa ℓ x i) :=
  opposite (P.hpt i true) (P.hpt i false) (P.gap i)

theorem full_roots (P : Split ℓ x) (hp : ℓ.Prime) (i : ι) (u : PowerSeries (ZMod ℓ)) :
    (curve ℓ x).toAffine.Equation (abscissa ℓ x i) u ↔ ∃! t : Bool, u = P.y i t := by
  letI : Fact ℓ.Prime := ⟨hp⟩
  have he : P.y i true ≠ P.y i false := sub_ne_zero.mp (P.gap i).ne_zero
  rw [← two_labels u (P.y i) he, split_equation (P.hpt i true) (P.hpt i false) (P.gap i),
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem jet_roots (P : Split ℓ x) (hp : ℓ.Prime) (K : ℕ) (i : ι) (u : Jet (ZMod ℓ) K) :
    let σ := cut (ZMod ℓ) K
    ((curve ℓ x).map σ).toAffine.Equation (σ (abscissa ℓ x i)) u ↔
      ∃! t : Bool, u = σ (P.y i t) := by
  letI : Fact ℓ.Prime := ⟨hp⟩
  letI : Nontrivial (Jet (ZMod ℓ) K) := Flatten.nontrivial_jet K
  intro σ
  have hs : Function.Surjective σ := fun z => ⟨Flatten.seriesLift z, Flatten.lift_eq z⟩
  have hn : σ (P.y i true) ≠ σ (P.y i false) := by
    rw [← sub_ne_zero, ← map_sub]
    exact ((P.gap i).map σ).ne_zero
  exact (quotient_roots σ hs (P.hpt i true) (P.hpt i false) (P.hy i) u).trans
    (two_labels u (fun t => σ (P.y i t)) hn)

end Split
end Roots

section Labels

theorem unique_labels {A : Type*} (y : ι → Bool → A) (u : ι → A) :
    (∀ i, ∃! b, u i = y i b) → ∃! ε : ι → Bool, ∀ i, u i = y i (ε i) := by
  intro h
  choose ε he using fun i => (h i).exists
  exact ⟨ε, he, fun e hel => funext fun i => (h i).unique (hel i) (he i)⟩

namespace Split

variable [Fintype ι] [LinearOrder ι] {ℓ : ℕ} {x : Var ι → Polynomial ℤ}

/-- The sign labelling exhausts all compatible tuples of vertical
coordinates in the full ring, without duplication. -/
theorem full_labels (P : Split ℓ x) (hp : ℓ.Prime) (u : ι → PowerSeries (ZMod ℓ))
    (hu : ∀ i, (curve ℓ x).toAffine.Equation (abscissa ℓ x i) (u i)) :
    ∃! ε : ι → Bool, ∀ i, u i = P.y i (ε i) :=
  unique_labels _ _ fun i => (P.full_roots hp i (u i)).mp (hu i)

/-- This statement includes the order-zero jet. -/
theorem finite_labels (P : Split ℓ x) (hp : ℓ.Prime) (K : ℕ) (u : ι → Jet (ZMod ℓ) K)
    (hu : ∀ i, ((curve ℓ x).map (cut (ZMod ℓ) K)).toAffine.Equation
      (cut (ZMod ℓ) K (abscissa ℓ x i)) (u i)) :
    ∃! ε : ι → Bool, ∀ i, u i = cut (ZMod ℓ) K (P.y i (ε i)) :=
  unique_labels (fun i b => cut (ZMod ℓ) K (P.y i b)) u
    (fun i => (P.jet_roots hp K i (u i)).mp (hu i))

end Split
end Labels

end ECIdentity.SplitFibre

end

#print axioms ECIdentity.SplitFibre.curve_assignment
#print axioms ECIdentity.SplitFibre.Split.frame_apply
#print axioms ECIdentity.SplitFibre.product_step
#print axioms ECIdentity.SplitFibre.rootCoeff_spec
#print axioms ECIdentity.SplitFibre.simple_root
#print axioms ECIdentity.SplitFibre.weierstrass_lift
#print axioms ECIdentity.SplitFibre.seed_point
#print axioms ECIdentity.SplitFibre.seed_difference
#print axioms ECIdentity.SplitFibre.seed_vertical
#print axioms ECIdentity.SplitFibre.centers_cast
#print axioms ECIdentity.SplitFibre.jet_coeff
#print axioms ECIdentity.SplitFibre.jet_zero
#print axioms ECIdentity.SplitFibre.curve_start
#print axioms ECIdentity.SplitFibre.abscissa_start
#print axioms ECIdentity.SplitFibre.sixth_linear
#print axioms ECIdentity.SplitFibre.familyTate_curve
#print axioms ECIdentity.SplitFibre.tateT_zero
#print axioms ECIdentity.SplitFibre.tateT_linear
#print axioms ECIdentity.SplitFibre.cut_tateT
#print axioms ECIdentity.SplitFibre.family_simple
#print axioms ECIdentity.SplitFibre.family_lift
#print axioms ECIdentity.SplitFibre.familyY_start
#print axioms ECIdentity.SplitFibre.familyY_equation
#print axioms ECIdentity.SplitFibre.familyY_simple
#print axioms ECIdentity.SplitFibre.familyY_gap
#print axioms ECIdentity.SplitFibre.family_D_unit
#print axioms ECIdentity.SplitFibre.familySplit_start
#print axioms ECIdentity.SplitFibre.primeSplit_start
#print axioms ECIdentity.SplitFibre.map_point
#print axioms ECIdentity.SplitFibre.map_assignment
#print axioms ECIdentity.SplitFibre.open_ext
#print axioms ECIdentity.SplitFibre.fibre_unique
#print axioms ECIdentity.SplitFibre.map_D_unit
#print axioms ECIdentity.SplitFibre.map_open
#print axioms ECIdentity.SplitFibre.Split.frame_hom
#print axioms ECIdentity.SplitFibre.Split.frame_atPoints
#print axioms ECIdentity.SplitFibre.Split.frame_delta
#print axioms ECIdentity.SplitFibre.Split.frame_sum
#print axioms ECIdentity.SplitFibre.opposite
#print axioms ECIdentity.SplitFibre.split_equation
#print axioms ECIdentity.SplitFibre.one_unit
#print axioms ECIdentity.SplitFibre.quotient_roots
#print axioms ECIdentity.SplitFibre.two_labels
#print axioms ECIdentity.SplitFibre.Split.gap
#print axioms ECIdentity.SplitFibre.Split.other_root
#print axioms ECIdentity.SplitFibre.Split.full_roots
#print axioms ECIdentity.SplitFibre.Split.jet_roots
#print axioms ECIdentity.SplitFibre.unique_labels
#print axioms ECIdentity.SplitFibre.Split.full_labels
#print axioms ECIdentity.SplitFibre.Split.finite_labels
