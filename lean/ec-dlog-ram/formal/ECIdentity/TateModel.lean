import ECIdentity.Synthesis
import ECIdentity.SplitFibre

/-!
# A finite Tate model from individual identities in formal power series

Fixed theta denominators are derived from the individual Tate coordinates
and separation of the abscissae. Only individual net and regular quotient
identifications enter as geometric hypotheses. The construction applies
the actual open specialization followed by the finite quotient map.
-/

noncomputable section

namespace ECIdentity.TateModel

open ECIdentity.TateAddition (thetaSeries lambdaSeries seriesNet IsSeriesX)
open ECIdentity.Scales (argument thetaScale quotientScale dilate)
open ECIdentity.Flatten (Jet geomSeries ratio)
open ECIdentity.Uniqueness (axis cut cut_nilpotent)
open ECIdentity.Reassembly (Encoding jetMap)
open ECIdentity.SplitFibre (Split curve abscissa)
open ECIdentity.JetSpecialize (OpenRing atOpenPoints signedValue)
open ECIdentity.Synthesis (Product Model)
open PowerSeries (constantCoeff)

variable {ι R : Type*} {B d h k a K ℓ : ℕ}

/-! ## Fixed theta units -/

section Coordinates

variable [CommRing R]

/-- The normalized abscissa X is independent of the sign. The scale
and the common additive shift are those of the horizontal coordinate.
There are no assumptions about the arguments of general net indices. -/
structure Coordinates (x : ι → PowerSeries R) where
  t : PowerSeries R
  ht : t.constantCoeff = 0
  linear : PowerSeries.coeff 1 t ≠ 0
  γ : (PowerSeries R)ˣ
  offset : PowerSeries R
  X : ι → PowerSeries R
  x_eq : ∀ i, x i = γ.val^2 * X i + offset
  U : ι → Bool → (PowerSeries R)ˣ
  uniform : ∀ i e, IsSeriesX t (U i e) (X i)

namespace Coordinates

variable {x : ι → PowerSeries R} (P : Coordinates x)

def lam : (PowerSeries R)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff (lambdaSeries P.t)) by
      rw [TateAddition.lambda_constant P.ht]
      exact isUnit_one)).unit

lemma lam_val : P.lam.val = lambdaSeries P.t := rfl

def g := P.γ * P.lam

lemma g_val : P.g.val = P.γ.val * lambdaSeries P.t := rfl

def points (ε : ι → Bool) (i : ι) := P.U i (ε i)

def single (ε : ι → Bool) (i : ι) : (PowerSeries R)ˣ :=
  (TateAddition.theta_unit P.ht (P.uniform i (ε i))).unit

lemma single_val (ε : ι → Bool) (i : ι) :
    (P.single ε i).val = thetaSeries P.t (P.points ε i) := rfl

variable [Fintype ι] [LinearOrder ι]

lemma axis_X (ε : ι → Bool) (i : ι) :
    IsSeriesX P.t (argument (axis i) (P.points ε)) (P.X i) := by
  rw [TateAddition.axis_eq, TateAddition.basis_argument]
  exact P.uniform i (ε i)

/-- Polarization at the two coordinate axes uses arbitrary pair scales.
The right side simplifies to the actual abscissa difference. In
particular the required pair theta factor is a unit. -/
theorem pair_unit (ε : ι → Bool) (i j : ι) (hij : IsUnit (x j - x i)) :
    IsUnit (thetaSeries P.t (P.points ε i * P.points ε j)) := by
  let y : ι → ι → (PowerSeries R)ˣ := fun _ _ => 1
  let W := seriesNet P.t P.g (P.points ε) (P.single ε) y
  have hs (k : ι) : W (axis k) = 1 :=
    TateAddition.series_single P.g (P.points ε) (P.single ε) y k (P.single_val ε k)
  have he : W (axis i + axis j) * W (axis i - axis j) = x j - x i := by
    have hp := TateAddition.series_polar P.ht P.g (P.points ε) (P.single ε) y
      (axis i) (axis j) P.g_val (P.axis_X ε i) (P.axis_X ε j)
    change _ = P.γ.val^2 * (P.X j - P.X i) * W (axis i)^2 * W (axis j)^2 at hp
    rw [hp, hs, hs, P.x_eq j, P.x_eq i]
    ring
  rw [← he] at hij
  have hu := (IsUnit.mul_iff.mp hij).1
  unfold W seriesNet Scales.value at hu
  rw [Scales.argument_add, TateAddition.axis_eq, TateAddition.axis_eq,
    TateAddition.basis_argument, TateAddition.basis_argument] at hu
  exact (IsUnit.mul_iff.mp hu).2


variable (sep : ∀ i j, i < j → IsUnit (x j - x i))

/-- Unused lower-triangular slots receive one. -/
def pair (ε : ι → Bool) (i j : ι) : (PowerSeries R)ˣ :=
  if h : i < j then (P.pair_unit ε i j (sep i j h)).unit else 1

lemma pair_val (ε : ι → Bool) {i j : ι} (hij : i < j) :
    (P.pair sep ε i j).val = thetaSeries P.t (P.points ε i * P.points ε j) := by
  simp only [pair, dif_pos hij, IsUnit.unit_spec]

def bases (ε : ι → Bool) (c : Fin a → (PowerSeries R)ˣ) :
    Joint.Bases (PowerSeries R) ι a where
  g := P.g
  lam := P.lam
  U := P.points ε
  x := P.single ε
  y := P.pair sep ε
  c := c

def Z (ε : ι → Bool) (v : ι → ℤ) := argument v (P.points ε)

def scale (ε : ι → Bool) (v : ι → ℤ) : PowerSeries R :=
  (thetaScale v P.g (P.points ε) (P.single ε) (P.pair sep ε)).val

def multiplier (ε : ι → Bool) (n : ℕ) (v : ι → ℤ) : PowerSeries R :=
  (quotientScale (n:ℤ) v P.g (P.points ε) (P.single ε) (P.pair sep ε)).val

/-- The two individual expressions are independent of the jet order
and of the external weights. -/
def net (ε : ι → Bool) (v : ι → ℤ) : PowerSeries R :=
  P.scale sep ε v * thetaSeries P.t (P.Z ε v)

def regular (ε : ι → Bool) (n : ℕ) (v : ι → ℤ) : PowerSeries R :=
  P.multiplier sep ε n v * ratio P.t (P.Z ε v) n

lemma as_seriesNet (ε : ι → Bool) :
    P.net sep ε = seriesNet P.t P.g (P.points ε) (P.single ε) (P.pair sep ε) := rfl

lemma as_quotientSeries (ε : ι → Bool) (n : ℕ) (v : ι → ℤ)
    (c : Fin a → (PowerSeries R)ˣ) :
    P.regular sep ε n v = Flatten.quotientSeries P.t (P.bases sep ε c) n v := rfl

lemma net_zero (ε : ι → Bool) : P.net sep ε 0 = 0 :=
  TateAddition.series_zero P.ht P.g (P.points ε) (P.single ε) (P.pair sep ε)

lemma regular_zero (ε : ι → Bool) (n : ℕ) : P.regular sep ε n 0 = (n : PowerSeries R) := by
  exact (Scales.at_zero (n:ℤ) P.g (P.points ε) (P.single ε) (P.pair sep ε)
    (fun z => ratio P.t z n) (by simpa only [Int.cast_natCast] using Flatten.ratio_at_one P.ht n)).trans
      (Int.cast_natCast n)

theorem regular_at_relation (ε : ι → Bool) (n : ℕ) (v : ι → ℤ) (hz : P.Z ε v = 1) :
    P.regular sep ε n v = (n : PowerSeries R) * P.multiplier sep ε n v := by
  rw [regular, hz, Flatten.ratio_at_one P.ht, mul_comm]

theorem regular_mul (ε : ι → Bool) (n : ℕ) (v : ι → ℤ) :
    P.regular sep ε n v * P.net sep ε v = P.net sep ε (dilate n v) := by
  refine Scales.theta_quotient (n:ℤ) v P.g (P.points ε) (P.single ε) (P.pair sep ε)
    (thetaSeries P.t) (fun z => ratio P.t z n) ?_
  intro z
  rw [zpow_natCast, Flatten.ratio_mul_theta P.ht]

/-- There is no cancellation by the possibly vanishing theta factor
at the variable argument. The remaining factor is always a unit. -/
theorem regular_iff (ε : ι → Bool) (n : ℕ) (v : ι → ℤ) (C : PowerSeries R) :
    C = P.regular sep ε n v ↔
    C * (P.scale sep ε v * geomSeries P.t (P.Z ε v) 1) =
      P.scale sep ε (dilate n v) * geomSeries P.t (P.Z ε v) n := by
  have hu : IsUnit (geomSeries P.t (P.Z ε v) 1) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [Flatten.geom_constant]; exact isUnit_one)
  exact Scales.regular_iff (n:ℤ) v P.g (P.points ε) (P.single ε) (P.pair sep ε) hu
    ((Flatten.ratio_iff P.t (P.Z ε v) n _).mp rfl) C

end Coordinates
end Coordinates

/-! ## External weights, full specializations and the individual identities -/

section Weights

variable {F : Type*} [Field F]

theorem lift_const (ℓ : ℕ) (E : Encoding F) (b : F) :
    constantCoeff (jetMap ℓ (E.lift 1 b)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, Reassembly.jetMap_apply,
    Polynomial.coeff_coe, Polynomial.coeff_map, Encoding.lift_zero, map_one]

def external (ℓ : ℕ) (E : Encoding F) (b : Fin a → F) (i : Fin a) :
    (PowerSeries (ZMod ℓ))ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff (jetMap ℓ (E.lift 1 (b i)))) by
      rw [lift_const]
      exact isUnit_one)).unit

lemma external_val (ℓ : ℕ) (E : Encoding F) (b : Fin a → F) (i : Fin a) :
    (external ℓ E b i).val = jetMap ℓ (E.lift 1 (b i)) := rfl

end Weights

variable [Fintype ι] [LinearOrder ι]
variable {x : JetHeight.Var ι → Polynomial ℤ}

def specialize (S : Split ℓ x) (ε : ι → Bool) : OpenRing ι →+* PowerSeries (ZMod ℓ) :=
  atOpenPoints (curve ℓ x) (abscissa ℓ x) (fun i => S.y i (ε i))
    (fun i => S.hpt i (ε i)) S.hD

lemma separated (S : Split ℓ x) (i j : ι) (hij : i < j) :
    IsUnit (abscissa ℓ x j - abscissa ℓ x i) :=
  ((JetSpecialize.unit_D_iff (curve ℓ x) (abscissa ℓ x) (fun i => S.y i true)
    (fun i => S.hpt i true)).mp S.hD).2 i j hij

/-- Only actual nonzero indices in the mixed product are required.
The hypotheses are equalities of full power series for one individual
factor at a time. No jet order or external weight enters here. -/
structure Geometry (M : Product ι B d h k) (S : Split ℓ x)
    (P : Coordinates (abscissa ℓ x)) : Prop where
  ord : ∀ ε z, z ∈ M.box → ∀ i, M.v z i ≠ 0 →
    specialize S ε (signedValue (M.v z i)) = P.net (separated S) ε (M.v z i)
  reg : ∀ ε z, z ∈ M.box → ∀ j, M.w z j ≠ 0 →
    specialize S ε (JetQuotient.quotient M.first (M.b j) (M.w z j)) =
      P.regular (separated S) ε (M.b j) (M.w z j)

variable {M : Product ι B d h k} {S : Split ℓ x} {P : Coordinates (abscissa ℓ x)}

theorem Geometry.ordinary (G : Geometry M S P) (ε : ι → Bool) (z : Digits.Word B d)
    (hz : z ∈ M.box) (i : Fin h) :
    specialize S ε (signedValue (M.v z i)) = P.net (separated S) ε (M.v z i) := by
  by_cases hv : M.v z i = 0
  · rw [hv, JetSpecialize.signed_zero, map_zero, Coordinates.net_zero]
  · exact G.ord ε z hz i hv

theorem Geometry.quotient (G : Geometry M S P) (ε : ι → Bool) (z : Digits.Word B d)
    (hz : z ∈ M.box) (j : Fin k) :
    specialize S ε (JetQuotient.quotient M.first (M.b j) (M.w z j)) =
      P.regular (separated S) ε (M.b j) (M.w z j) := by
  by_cases hv : M.w z j = 0
  · rw [hv, JetQuotient.quotient_zero M.first (M.odd j), map_natCast, Coordinates.regular_zero]
  · exact G.reg ε z hz j hv

/-! ## The actual finite model -/

section Model

variable {F : Type*} [Field F]

def seriesBases (S : Split ℓ x) (P : Coordinates (abscissa ℓ x)) (E : Encoding F)
    (b : Fin a → F) (ε : ι → Bool) : Joint.Bases (PowerSeries (ZMod ℓ)) ι a :=
  P.bases (separated S) ε (external ℓ E b)

def jetBases (K : ℕ) (S : Split ℓ x) (P : Coordinates (abscissa ℓ x)) (E : Encoding F)
    (b : Fin a → F) (ε : ι → Bool) : Joint.Bases (Jet (ZMod ℓ) K) ι a :=
  Flatten.mapBases (cut (ZMod ℓ) K) (seriesBases S P E b ε)

theorem jet_lambda (K : ℕ) (S : Split ℓ x) (P : Coordinates (abscissa ℓ x)) (E : Encoding F)
    (b : Fin a → F) (ε : ι → Bool) :
    (jetBases K S P E b ε).lam.val = Boxes.jacobi K (cut (ZMod ℓ) K P.t) :=
  Flatten.cut_lam P.ht (seriesBases S P E b ε) P.lam_val K

theorem jet_external (K : ℕ) (S : Split ℓ x) (P : Coordinates (abscissa ℓ x)) (E : Encoding F)
    (b : Fin a → F) (ε : ι → Bool) (i : Fin a) :
    ((jetBases K S P E b ε).c i).val = cut (ZMod ℓ) K (jetMap ℓ (E.lift 1 (b i))) := rfl

theorem Geometry.jet_ordinary (G : Geometry M S P) (K : ℕ) (E : Encoding F)
    (b : Fin a → F) (ε : ι → Bool) (z : Digits.Word B d) (hz : z ∈ M.box) (i : Fin h) :
    ((S.frame M K).fib ε).φ (signedValue (M.v z i)) =
      Joint.ordinary K (cut (ZMod ℓ) K P.t) (jetBases K S P E b ε) (M.v z i) := by
  rw [Split.frame_apply]
  change cut (ZMod ℓ) K (specialize S ε (signedValue (M.v z i))) = _
  rw [G.ordinary ε z hz i]
  exact Flatten.cut_ordinarySeries P.ht (seriesBases S P E b ε) (M.v z i) K

theorem Geometry.jet_quotient (G : Geometry M S P) (K : ℕ) (E : Encoding F)
    (b : Fin a → F) (ε : ι → Bool) (z : Digits.Word B d) (hz : z ∈ M.box) (j : Fin k) :
    ((S.frame M K).fib ε).φ (JetQuotient.quotient M.first (M.b j) (M.w z j)) =
      Joint.quotient (cut_nilpotent P.t P.ht K) (jetBases K S P E b ε) (M.b j) (M.w z j) := by
  rw [Split.frame_apply]
  change cut (ZMod ℓ) K
    (specialize S ε (JetQuotient.quotient M.first (M.b j) (M.w z j))) = _
  rw [G.quotient ε z hz j]
  exact Flatten.cut_quotientSeries P.ht (seriesBases S P E b ε) (M.b j) (M.w z j) K

/-- Assemble all the fields of the finite model. Only the nonvanishing
of the jet parameter uses the lower bound on the order. -/
def model (M : Product ι B d h k) (S : Split ℓ x) (P : Coordinates (abscissa ℓ x))
    (hK : 1 ≤ K) (E : Encoding F) (b : Fin a → F) (G : Geometry M S P) :
    Model M K ℓ x (fun j => E.lift 1 (b j)) where
  frame := S.frame M K
  t := cut (ZMod ℓ) K P.t
  tn := Flatten.cut_parameter_ne_zero P.t hK P.linear
  ht := cut_nilpotent P.t P.ht K
  A := jetBases K S P E b
  jac := jet_lambda K S P E b
  ord := G.jet_ordinary K E b
  reg := G.jet_quotient K E b
  ext := jet_external K S P E b

lemma model_apply (hK : 1 ≤ K) (E : Encoding F) (b : Fin a → F) (G : Geometry M S P)
    (ε : ι → Bool) (f : OpenRing ι) :
    ((model M S P hK E b G).frame.fib ε).φ f =
      cut (ZMod ℓ) K (specialize S ε f) := rfl

end Model

/-! ## Recovering the quotient formula from a multiplication identity

This alternative path does not require a theta formula for any division
polynomial. The multiplication identity is sufficient away from a true
relation. At a true relation it carries no information, and the proof
uses the neighboring values and the formal leading coefficient instead.
-/

section Relations

variable {v : ι → ℤ}

omit [LinearOrder ι] [Fintype ι] in
theorem theta_factored [CommRing R] {t : PowerSeries R} (ht : t.constantCoeff = 0)
    (z : (PowerSeries R)ˣ) :
    thetaSeries t z = (1-z.val) * geomSeries t z 1 := by
  apply TateAddition.ext_cuts
  intro n
  rw [TateAddition.cut_theta ht, map_mul, map_sub, map_one, Flatten.cut_geom ht,
    ← TateAddition.unitMap_val, Boxes.geomTheta_cancel]
  rfl

omit [Fintype ι] in
lemma axis_identification (i : ι) : JetQuotient.axis i = axis i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [JetQuotient.axis, Uniqueness.axis]
  simp [JetQuotient.axis, Uniqueness.axis, h]

omit [LinearOrder ι] [Fintype ι] in
lemma dilate_eq (n : ℕ) (v : ι → ℤ) : dilate (n:ℤ) v = n • v := by
  funext i
  simp [dilate]

omit [LinearOrder ι] [Fintype ι] in
lemma odd_degree {n : ℕ} (hn : Odd n) :
    (n:ℤ)^2 - 1 = 2*(Division.formalDegree n : ℤ) := by
  have he := congrArg (Nat.cast : ℕ → ℤ) (Division.two_degree_add_one hn)
  push_cast at he
  omega

namespace Coordinates

variable [CommRing R] {X : ι → PowerSeries R} (P : Coordinates X)
variable (sep : ∀ i j, i < j → IsUnit (X j - X i))

theorem net_on_axis (ε : ι → Bool) (i : ι) :
    P.net sep ε (JetQuotient.axis i) = 1 := by
  rw [axis_identification]
  exact TateAddition.series_single P.g (P.points ε) (P.single ε) (P.pair sep ε)
    i (P.single_val ε i)

lemma net_at_relation (ε : ι → Bool) (hz : P.Z ε v = 1) :
    P.net sep ε v = 0 := by
  rw [net, theta_factored P.ht, hz, Units.val_one, sub_self, zero_mul, mul_zero]

theorem net_ne_zero [IsDomain R] (ε : ι → Bool) (hz : P.Z ε v ≠ 1) :
    P.net sep ε v ≠ 0 := by
  rw [net, theta_factored P.ht]
  have hu : IsUnit (geomSeries P.t (P.Z ε v) 1) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [Flatten.geom_constant]; exact isUnit_one)
  refine mul_ne_zero (Units.ne_zero _) (mul_ne_zero (sub_ne_zero.mpr ?_) hu.ne_zero)
  exact fun h => hz (Units.ext h.symm)

/-- The signs here agree with the leading term of the homogenized
odd division polynomial, including when the image of n vanishes. -/
theorem regular_neighbors (ε : ι → Bool) (i : ι) {n : ℕ} (hn : Odd n) (hz : P.Z ε v = 1) :
    P.regular sep ε n v = (n : PowerSeries R) *
      (- (P.net sep ε (v + JetQuotient.axis i) * P.net sep ε (v - JetQuotient.axis i))) ^
        Division.formalDegree n := by
  have he := Scales.regular_at_relation (n:ℤ) (Division.formalDegree n) (odd_degree hn)
    v (JetQuotient.axis i) P.g (P.points ε) (P.single ε) (P.pair sep ε)
    (thetaSeries P.t) (fun z => ratio P.t z n) (TateAddition.theta_inv P.ht)
    (by simpa only [Int.cast_natCast] using Flatten.ratio_at_one P.ht n)
    hz (P.net_on_axis sep ε i)
  rw [Int.cast_natCast] at he
  exact he

end Coordinates

end Relations

section Multiplication

variable {n : ℕ} {v : ι → ℤ}

/-- In this case the proof only uses the specialization of the three
neighboring determinants. No cancellation or genericity is needed. -/
theorem quotient_at_relation (S : Split ℓ x) (P : Coordinates (abscissa ℓ x))
    (ε : ι → Bool) (i : ι) (hn : Odd n) (hz : P.Z ε v = 1)
    (hw : specialize S ε (signedValue v) = P.net (separated S) ε v)
    (hp : specialize S ε (signedValue (v + JetQuotient.axis i)) =
      P.net (separated S) ε (v + JetQuotient.axis i))
    (hm : specialize S ε (signedValue (v - JetQuotient.axis i)) =
      P.net (separated S) ε (v - JetQuotient.axis i)) :
    specialize S ε (JetQuotient.quotient i n v) = P.regular (separated S) ε n v := by
  let W := specialize S ε ∘ signedValue
  have h0 : W v = 0 := hw.trans (P.net_at_relation (separated S) ε hz)
  have he : specialize S ε (JetQuotient.quotient i n v) =
      Division.regular (curve ℓ x) W (JetQuotient.axis i) (abscissa ℓ x i) n v :=
    JetQuotient.specialize_quotient (curve ℓ x) (abscissa ℓ x) (fun j => S.y j (ε j))
      (fun j => S.hpt j (ε j)) S.hD i n v
  rw [he, Division.regular_at_zero _ _ _ hn h0, P.regular_neighbors (separated S) ε i hn hz]
  simp only [W, Function.comp_apply, hp, hm]

/-- A nonconstant series with zero constant coefficient can still be
cancelled in a domain. A true relation is handled separately. -/
theorem quotient_of_mul [Fact ℓ.Prime] (S : Split ℓ x) (P : Coordinates (abscissa ℓ x))
    (ε : ι → Bool) (i : ι) (hn : Odd n)
    (hw : specialize S ε (signedValue v) = P.net (separated S) ε v)
    (hp : specialize S ε (signedValue (v + JetQuotient.axis i)) =
      P.net (separated S) ε (v + JetQuotient.axis i))
    (hm : specialize S ε (signedValue (v - JetQuotient.axis i)) =
      P.net (separated S) ε (v - JetQuotient.axis i))
    (hd : specialize S ε (signedValue (n • v)) = P.net (separated S) ε (n • v))
    (hmul : P.Z ε v ≠ 1 → specialize S ε (signedValue (n • v)) =
      specialize S ε (signedValue v) * specialize S ε (JetQuotient.quotient i n v)) :
    specialize S ε (JetQuotient.quotient i n v) = P.regular (separated S) ε n v := by
  by_cases hz : P.Z ε v = 1
  · exact quotient_at_relation S P ε i hn hz hw hp hm
  apply mul_right_cancel₀ (P.net_ne_zero (separated S) ε hz)
  rw [P.regular_mul, dilate_eq, ← hd, hmul hz, hw, mul_comm]

/-- An alternative to assuming the individual quotient identification.
Only multiplication on nonrelations enters this criterion. -/
theorem Geometry.of_mul [Fact ℓ.Prime]
    (hw : ∀ ε v, specialize S ε (signedValue v) = P.net (separated S) ε v)
    (hmul : ∀ ε z, z ∈ M.box → ∀ j, P.Z ε (M.w z j) ≠ 1 →
      specialize S ε (signedValue (M.b j • M.w z j)) =
        specialize S ε (signedValue (M.w z j)) *
          specialize S ε (JetQuotient.quotient M.first (M.b j) (M.w z j))) :
    Geometry M S P where
  ord ε z _ i _ := hw ε (M.v z i)
  reg ε z hz j _ := quotient_of_mul S P ε M.first (M.odd j)
    (hw ε _) (hw ε _) (hw ε _) (hw ε _) (hmul ε z hz j)

/-- The multiplication law can itself be taken on the open universal
ring before specializing. -/
theorem Geometry.of_generic [Fact ℓ.Prime] {A : Type*} [CommRing A]
    {τ : OpenRing ι →+* A}
    (generic : Division.Generic (JetQuotient.curve ι) signedValue (JetQuotient.axis M.first)
      (JetQuotient.xCoord M.first) τ)
    (hw : ∀ ε v, specialize S ε (signedValue v) = P.net (separated S) ε v) :
    Geometry M S P := by
  refine Geometry.of_mul hw ?_
  intro ε z _ j _
  have he := congrArg (specialize S ε) (generic.mul_odd (M.odd j) (M.w z j))
  rw [map_mul] at he
  exact he

end Multiplication

section Bounded

/-- It suffices to check the two families of individual identities on
the bounded index sets of the mixed input. -/
theorem Geometry.of_bounded (hb : ∀ j, M.b j ≤ B)
    (hw : ∀ ε (v : ι → ℤ), (∑ i, (v i).natAbs) ≤ M.H → v ≠ 0 →
      specialize S ε (signedValue v) = P.net (separated S) ε v)
    (hc : ∀ ε (n : ℕ), Odd n → n ≤ B → ∀ v : ι → ℤ,
      (∑ i, (v i).natAbs) ≤ M.H → v ≠ 0 →
      specialize S ε (JetQuotient.quotient M.first n v) =
        P.regular (separated S) ε n v) :
    Geometry M S P where
  ord ε z hz i hv := hw ε _ (M.hv z hz i) hv
  reg ε z hz j hv := hc ε _ (M.odd j) (hb j) _ (M.hw z hz j) hv

omit [LinearOrder ι] in
lemma multiple_bound {v : ι → ℤ} {H n : ℕ} (hn : n ≤ B) (hv : (∑ i, (v i).natAbs) ≤ H) :
    (∑ i, ((n • v) i).natAbs) ≤ B*H := by
  simp only [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast, ← Finset.mul_sum]
  exact Nat.mul_le_mul hn hv

/-- Finite version of the multiplication criterion. The larger radius
covers the two neighbors and the dilated index used in the proof.
No theta quotient formula is required, even at a nonzero relation. -/
theorem Geometry.of_bounded_mul [Fact ℓ.Prime] (hb : ∀ j, M.b j ≤ B)
    (hw : ∀ ε (v : ι → ℤ), (∑ i, (v i).natAbs) ≤ max (M.H+2) (B*M.H) → v ≠ 0 →
      specialize S ε (signedValue v) = P.net (separated S) ε v)
    (hmul : ∀ ε z, z ∈ M.box → ∀ j, P.Z ε (M.w z j) ≠ 1 →
      specialize S ε (signedValue (M.b j • M.w z j)) =
        specialize S ε (signedValue (M.w z j)) *
          specialize S ε (JetQuotient.quotient M.first (M.b j) (M.w z j))) :
    Geometry M S P := by
  have hall (ε : ι → Bool) (v : ι → ℤ) (hv : (∑ i, (v i).natAbs) ≤ max (M.H+2) (B*M.H)) :
      specialize S ε (signedValue v) = P.net (separated S) ε v := by
    by_cases hz : v = 0
    · rw [hz, JetSpecialize.signed_zero, map_zero, Coordinates.net_zero]
    · exact hw ε v hv hz
  refine ⟨fun ε z hz i _ => hall ε _ ((M.hv z hz i).trans (by omega)),?_⟩
  intro ε z hz j _
  have hv := M.hw z hz j
  obtain ⟨hp,hm⟩ := JetQuotient.shift_bounds M.first _ _ hv
  exact quotient_of_mul S P ε M.first (M.odd j)
    (hall ε _ (hv.trans (by omega))) (hall ε _ (le_max_of_le_left hp))
    (hall ε _ (le_max_of_le_left hm)) (hall ε _ (le_max_of_le_right (multiple_bound (hb j) hv)))
    (hmul ε z hz j)

end Bounded

section Precision

variable {F : Type*} [Field F]

omit [LinearOrder ι] in
theorem truncation_pos (M : Product ι B d h k) (E : Encoding F) (J : Fin a → ℕ) :
    1 ≤ M.truncation E Finset.univ J := by
  unfold MixedRecovery.Mixed.truncation Reassembly.degreeLimit
  exact Nat.mul_pos (by omega) (by omega)

/-- Use the degree limit already fixed by the integer recovery theorem. -/
def at_precision (M : Product ι B d h k) (S : Split ℓ x) (P : Coordinates (abscissa ℓ x))
    (E : Encoding F) (b : Fin a → F) (J : Fin a → ℕ) (G : Geometry M S P) :
    Model M (M.truncation E Finset.univ J) ℓ x (fun j => E.lift 1 (b j)) :=
  model M S P (truncation_pos M E J) E b G

end Precision

#print axioms Coordinates.lam_val
#print axioms Coordinates.g_val
#print axioms Coordinates.single_val
#print axioms Coordinates.axis_X
#print axioms Coordinates.pair_unit
#print axioms Coordinates.pair_val
#print axioms Coordinates.as_seriesNet
#print axioms Coordinates.as_quotientSeries
#print axioms Coordinates.net_zero
#print axioms Coordinates.regular_zero
#print axioms Coordinates.regular_at_relation
#print axioms Coordinates.regular_mul
#print axioms Coordinates.regular_iff
#print axioms lift_const
#print axioms external_val
#print axioms separated
#print axioms Geometry.ordinary
#print axioms Geometry.quotient
#print axioms jet_lambda
#print axioms jet_external
#print axioms Geometry.jet_ordinary
#print axioms Geometry.jet_quotient
#print axioms model_apply
#print axioms theta_factored
#print axioms axis_identification
#print axioms dilate_eq
#print axioms odd_degree
#print axioms Coordinates.net_on_axis
#print axioms Coordinates.net_at_relation
#print axioms Coordinates.net_ne_zero
#print axioms Coordinates.regular_neighbors
#print axioms quotient_at_relation
#print axioms quotient_of_mul
#print axioms Geometry.of_mul
#print axioms Geometry.of_generic
#print axioms Geometry.of_bounded
#print axioms multiple_bound
#print axioms Geometry.of_bounded_mul
#print axioms truncation_pos
#print axioms model
#print axioms at_precision

end ECIdentity.TateModel
end
