import ECIdentity.Division
import ECIdentity.DivisionHeight
import ECIdentity.JetSpecialize

/-!
# Integral height of the regular odd quotient

The net values here are JetSpecialize.signedValue in the localization
at the actual product of the vertical discriminants and horizontal
differences. The quotient is Division.regular for mathlib's division
polynomial. Both the determinant and division polynomial estimates
are used without extra degree or mass assumptions.

For L = (H+2)² the three net values use one common scale D^L.
The binary form uses degree (b²-1)/2, so one final factor D^L gives
the exponent L b². All equalities are valid without cancelling any
net value. The origin calculation uses the actual single-row signed
determinants. The specialization formulas allow coefficients in any
commutative ring in which the input D is a unit.

The estimates concern the regular expression itself. Its identification
with a quotient through a multiplication law and the geometric vanishing
criterion for a net are separate assertions.
-/

noncomputable section

namespace ECIdentity.JetQuotient

open Finset ECIdentity.JetHeight ECIdentity.JetSpecialize ECIdentity.Division
open scoped Classical

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Clearing

def axis (i : ι) : ι → ℤ := fun j => if j = i then 1 else 0

def includeGround (ι : Type*) [Fintype ι] [LinearOrder ι] : Ground ι →+* OpenRing ι :=
  (algebraMap (Coord ι) (OpenRing ι)).comp (project ι)

def groundD (ι : Type*) [Fintype ι] [LinearOrder ι] : Ground ι :=
  D (genericCurve ι) genericX

def delta (ι : Type*) [Fintype ι] [LinearOrder ι] : OpenRing ι :=
  includeGround ι (groundD ι)

def curve (ι : Type*) [Fintype ι] [LinearOrder ι] : WeierstrassCurve (OpenRing ι) :=
  (genericCurve ι).map (includeGround ι)

def xCoord (i : ι) : OpenRing ι := includeGround ι (genericX i)

/-- The actual regular quotient using the universal signed determinants
and the odd division polynomial, homogenized to its formal degree. -/
def quotient (i : ι) (b : ℕ) (v : ι → ℤ) : OpenRing ι :=
  regular (curve ι) signedValue (axis i) (xCoord i) b v

/-- The unreduced signed determinant polynomial includes W₀=0. -/
def clearedNet (K : ℕ) (v : ι → ℤ) : Ground ι :=
  if v = 0 then 0 else integralNet K (JetSpecialize.multiplicity v) (branch v) (signedOrders v)

/-- Homogeneity of the quotient requires one common scale for all three
indices v, v+e and v-e. -/
def raw (H b : ℕ) (i : ι) (v : ι → ℤ) : Ground ι :=
  groundD ι ^ ((H+2)^2) *
    regular (genericCurve ι) (clearedNet (H+2)) (axis i) (genericX i) b v

theorem axis_size (i : ι) : ∑ j, (axis i j).natAbs = 1 := by
  simp [axis, apply_ite Int.natAbs]

theorem shift_bounds (i : ι) (v : ι → ℤ) (H : ℕ) (hv : ∑ j, (v j).natAbs ≤ H) :
    (∑ j, ((v + axis i) j).natAbs) ≤ H+2 ∧ (∑ j, ((v - axis i) j).natAbs) ≤ H+2 := by
  have h : (∑ j, ((v j).natAbs + (axis i j).natAbs)) ≤ H+2 := by
    rw [sum_add_distrib, axis_size]
    omega
  constructor
  · exact (sum_le_sum (fun j _ => Int.natAbs_add_le (v j) (axis i j))).trans h
  · refine le_trans (sum_le_sum (fun j _ => ?_)) h
    rw [Pi.sub_apply, sub_eq_add_neg]
    exact (Int.natAbs_add_le _ _).trans (by rw [Int.natAbs_neg])

theorem map_net (K : ℕ) (v : ι → ℤ) (hK : ∑ j, (v j).natAbs ≤ K) :
    includeGround ι (clearedNet K v) = delta ι ^ (K^2) * signedValue v := by
  by_cases h : v = 0
  · rw [h, signed_zero, mul_zero]
    simp [clearedNet]
  rw [clearedNet, signedValue, if_neg h, if_neg h]
  exact openValue_cleared (JetSpecialize.multiplicity v) (branch v) (signedOrders v) K hK

theorem net_budget (K : ℕ) (v : ι → ℤ) (hK : ∑ j, (v j).natAbs ≤ K) :
    Budget (clearedNet K v) (24*(Fintype.card ι)^2*K^2) (40*(Fintype.card ι)^2*K^2) := by
  rw [clearedNet]
  split
  · exact Bound.zero _ _
  · exact integralNet_bound K (JetSpecialize.multiplicity v) hK (branch v) (signedOrders v)
      (poleList_le (lexColumns (JetSpecialize.multiplicity v)))

theorem map_numerator (H : ℕ) (i : ι) (v : ι → ℤ) (hv : ∑ j, (v j).natAbs ≤ H) :
    includeGround ι (numerator (clearedNet (H+2)) (axis i) (genericX i) v) =
      (delta ι ^ ((H+2)^2))^2 * numerator signedValue (axis i) (xCoord i) v := by
  obtain ⟨hp, hm⟩ := shift_bounds i v H hv
  simp only [numerator, xCoord, map_sub, map_mul, map_pow, map_net _ v (hv.trans (by omega :
    H ≤ H+2)), map_net _ _ hp, map_net _ _ hm]
  ring

/-- Clearing the exact exponent uses only the homogeneous identity.
The argument does not cancel a net value, even over the generic ring. -/
theorem map_raw (H b : ℕ) (hb : Odd b) (i : ι) (v : ι → ℤ)
    (hv : ∑ j, (v j).natAbs ≤ H) :
    includeGround ι (raw H b i v) =
      delta ι ^ ((H+2)^2*b^2) * quotient i b v := by
  have hK := hv.trans (by omega : H ≤ H+2)
  rw [raw, map_mul, map_pow, regular, map_form, map_numerator H i v hv, map_pow,
    map_net _ _ hK, mul_pow, form, Telescope.homogeneous_scale, quotient, regular, form,
    ← two_degree_add_one hb, pow_mul (delta ι) ((H+2)^2),
    pow_succ' (delta ι ^ ((H+2)^2)) (2*formalDegree b),
    mul_assoc (delta ι ^ ((H+2)^2))]
  rfl

end Clearing

section SpecialIndices

omit [Fintype ι] in
theorem axis_ne_zero (i : ι) : axis i ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp [axis] at hi

/-- If exactly one point has multiplicity one, the full signed
prefactor is the sign at that point, and there is no pair denominator. -/
theorem single_factors {R : Type*} [CommRing R] (W : WeierstrassCurve R) (x y : ι → R)
    (m : ι → ℕ) (pos : ι → Bool) (i : ι) (hm : ∀ j, m j = if j = i then 1 else 0) :
    prefactor m W x y pos = sign (pos i) ∧ pairProduct x (pairExponent m pos) = 1 := by
  have hs : ∑ j, m j = 1 := by simp [hm]
  have ht (j) : halfPairs (m j) = 0 := by
    rw [hm]
    split <;> simp [halfPairs]
  have hp (j k) (hk : k ∈ later j) : m j * m k = 0 := by
    have hne : j ≠ k := (mem_filter.mp hk).2.ne
    by_cases hji : j = i
    · subst j
      rw [hm k, if_neg (Ne.symm hne), mul_zero]
    · rw [hm j, if_neg hji, zero_mul]
  have hl (j) : ∑ k ∈ later j, m j * m k = 0 := sum_eq_zero (hp j)
  constructor
  · simp only [prefactor, ht, sum_const_zero, hs, mul_one, hl, add_zero,
      pow_zero, prod_const_one, one_mul]
    rw [prod_eq_single_of_mem i (mem_univ _)]
    · rw [hm i, if_pos rfl, pow_one]
    · intro j _ hj
      rw [hm j, if_neg hj, pow_zero]
  · exact prod_eq_one fun j _ => prod_eq_one fun k hk => by
      simp [pairExponent, hp j k hk]

theorem single_determinant {R : Type*} [CommRing R] (x : ι → R) (η : ι → PowerSeries R)
    (m : ι → ℕ) (hs : ∑ j, m j = 1) :
    (actual m x η (poleList (lexColumns m))).det = 1 := by
  have hc : Fintype.card (Rows m) = 1 := (card_rows m).trans hs
  letI : Unique (Rows m) := Classical.choice (Fintype.card_eq_one_iff_nonempty_unique.mp hc)
  have hr (r : Rows m) : r.2.val = 0 := by
    have h := row_lt_sum m r
    omega
  have hp (r : Rows m) : poleList (lexColumns m) r = 0 := by
    have h := (lexColumns m r).isLt
    rw [poleList, if_pos (by omega)]
  rw [Matrix.det_unique]
  simp [actual, hp, hr, entry, evenPart, oddPart]

theorem signed_one_support (i : ι) (v : ι → ℤ) (hv : v ≠ 0)
    (hm : ∀ j, (v j).natAbs = if j = i then 1 else 0) :
    signedValue v = sign (branch v i) := by
  let m := JetSpecialize.multiplicity v
  have hs : ∑ j, m j = 1 := by simp [m, JetSpecialize.multiplicity, hm]
  rw [signedValue, if_neg hv]
  obtain ⟨η, _, _, he⟩ := openValue_spec m (branch v) (signedOrders v)
  let f := algebraMap (Coord ι) (OpenRing ι)
  have h := single_factors (familyCurve f) (familyX f) (familyY f) m (branch v) i hm
  rw [h.1, h.2, mul_one] at he
  have hd : (actual m (familyX f) η (signedOrders v)).det = 1 :=
    single_determinant _ _ m hs
  rw [hd, mul_one] at he
  exact he

theorem signed_axis (i : ι) : signedValue (axis i) = 1 := by
  rw [signed_one_support i (axis i) (axis_ne_zero i)
    (fun j => by simp [axis, apply_ite Int.natAbs])]
  simp [axis, branch, sign]

theorem signed_neg_axis (i : ι) : signedValue (-axis i) = -1 := by
  rw [signed_one_support i (-axis i) (neg_ne_zero.mpr (axis_ne_zero i))
    (fun j => by simp [axis, apply_ite Int.natAbs])]
  simp [axis, branch, sign]

/-- The value at the origin follows from the 1-by-1 determinants alone. -/
theorem quotient_zero (i : ι) {b : ℕ} (hb : Odd b) : quotient i b 0 = b := by
  rw [quotient, regular_at_zero _ _ _ hb signed_zero, zero_add, zero_sub,
    signed_axis, signed_neg_axis]
  simp

/-- At any specialized zero the leading formal coefficient gives the
regular value, including in characteristics dividing b. -/
theorem special_zero {R : Type*} [CommRing R] (σ : OpenRing ι →+* R)
    (i : ι) {b : ℕ} (hb : Odd b) (v : ι → ℤ) (hz : σ (signedValue v) = 0) :
    σ (quotient i b v) =
      b * (-(σ (signedValue (v+axis i)) * σ (signedValue (v-axis i)))) ^ formalDegree b := by
  rw [quotient, map_regular]
  exact regular_at_zero _ _ _ hb hz

end SpecialIndices

section Estimates

def scale (ι : Type*) [Fintype ι] (H : ℕ) := (Fintype.card ι)^2*(H+2)^2

omit [LinearOrder ι] in
theorem scale_pos (i : ι) (H : ℕ) : 0 < scale ι H := by
  have hs : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  exact Nat.mul_pos (Nat.pow_pos hs) (Nat.pow_pos (by omega : 0 < H+2))

theorem groundD_budget (ι : Type*) [Fintype ι] [LinearOrder ι] :
    Budget (groundD ι) (5*(Fintype.card ι)^2) (5*(Fintype.card ι)^2) := by
  have h := padding_budget 1 (fun _ : ι => 0) (fun _ => true)
  simpa [padding, groundD, D, pairProduct, pairExponent] using h

theorem padding_bound (ι : Type*) [Fintype ι] [LinearOrder ι] (H : ℕ) :
    Budget (groundD ι ^ ((H+2)^2)) (5*scale ι H) (5*scale ι H) := by
  simpa only [scale, mul_assoc] using (groundD_budget ι).pow ((H+2)^2)

theorem net_scaled_bound (H : ℕ) (v : ι → ℤ) (hv : ∑ j, (v j).natAbs ≤ H+2) :
    Budget (clearedNet (H+2) v) (24*scale ι H) (40*scale ι H) := by
  simpa only [scale, mul_assoc] using net_budget (H+2) v hv

omit [Fintype ι] [LinearOrder ι] in
theorem subtract_bound {p q : Ground ι} {d h : ℕ} (hp : Budget p d h) (hq : Budget q d h) :
    Budget (p-q) d (h+1) := by
  refine (Bound.sub hp hq).mono (max_self _).le ?_
  rw [pow_succ]
  omega

/-- The common degree and mass budget for D^(2L)X_v and D^(2L)W_v². -/
theorem arguments_bound (H : ℕ) (i : ι) (v : ι → ℤ) (hv : ∑ j, (v j).natAbs ≤ H) :
    Budget (numerator (clearedNet (H+2)) (axis i) (genericX i) v)
      (49*scale ι H) (80*scale ι H + 1) ∧
    Budget (clearedNet (H+2) v ^ 2) (49*scale ι H) (80*scale ι H + 1) := by
  have ht := scale_pos i H
  obtain ⟨hp, hm⟩ := shift_bounds i v H hv
  have hx : Budget (genericX i) 1 0 := generic_x_bound i
  have hs := (net_scaled_bound H v (hv.trans (Nat.le_add_right _ _))).pow 2
  have hpm := (net_scaled_bound H _ hp).mul (net_scaled_bound H _ hm)
  refine ⟨?_, hs.mono (by omega) (by omega)⟩
  have h₁ := (hx.mul hs).mono (by omega : 1 + 24*scale ι H*2 ≤ 49*scale ι H)
    (by omega : 0 + 40*scale ι H*2 ≤ 80*scale ι H)
  have h₂ := hpm.mono (by omega : 24*scale ι H+24*scale ι H ≤ 49*scale ι H)
    (by omega : 40*scale ι H+40*scale ι H ≤ 80*scale ι H)
  exact (subtract_bound h₁ h₂).mono le_rfl (by omega)

theorem homogeneous_degree (a c d j : ℕ) (hj : j ≤ d) :
    a+c*j+c*(d-j) = a+c*d := by
  rw [add_assoc, ← mul_add, Nat.add_sub_of_le hj]

omit [Fintype ι] [LinearOrder ι] in
theorem homogeneous_bound (c : ℕ → Ground ι) (d : ℕ) (p q : Ground ι)
    {D₀ H₀ D₁ H₁ : ℕ}
    (hc : ∀ j ≤ d, ∀ u ∈ (c j).support, degWeight u ≤ D₀)
    (hs : ∑ j ∈ range (d+1), mass (c j) ≤ 8^H₀)
    (hp : Budget p D₁ H₁) (hq : Budget q D₁ H₁) :
    Budget (Telescope.homogeneous c d p q) (D₀+D₁*d) (H₀+H₁*d) := by
  have ht (j) (hj : j ∈ range (d+1)) :
      Bound (c j * p^j * q^(d-j)) (D₀+D₁*d) (mass (c j) * 8^(H₁*d)) := by
    have hj' : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
    have h₀ : Bound (c j) D₀ (mass (c j)) := ⟨hc j hj', le_rfl⟩
    have h := (h₀.mul (hp.pow j)).mul (hq.pow (d-j))
    rwa [homogeneous_degree _ _ _ _ hj', mul_assoc (mass (c j)), ← pow_add,
      ← mul_add, Nat.add_sub_of_le hj'] at h
  refine (Bound.sum (range (d+1)) _ (fun j => mass (c j) * 8^(H₁*d)) ht).mono le_rfl ?_
  rw [← sum_mul, pow_add]
  exact Nat.mul_le_mul_right _ hs

omit [LinearOrder ι] in
theorem scale_ge_four (i : ι) (H : ℕ) : 4 ≤ scale ι H := by
  have hs : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  exact (Nat.pow_le_pow_left (by omega : 2 ≤ H + 2) 2).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos hs))

theorem final_arithmetic (t d B : ℕ) (ht : 4 ≤ t) (hB : 2*d+1 = B) :
    5*t+(B+49*t*d) ≤ 25*t*B ∧
    5*t+(B-3+(80*t+1)*d) ≤ 41*t*B := by
  have hle : 4*B ≤ t*B := Nat.mul_le_mul_right B ht
  have he : t*B = 2*(t*d)+t := by rw [← hB]; ring
  rw [mul_assoc 49, add_mul (80*t), mul_assoc 80, one_mul, mul_assoc 25, mul_assoc 41]
  omega

/-- This bound uses the full coefficient mass of the actual division
polynomial. Each coefficient contributes with its own mass, so no
factor counting the number of homogeneous terms is needed. -/
theorem raw_bound (H b : ℕ) (hb : Odd b) (i : ι) (v : ι → ℤ)
    (hv : ∑ j, (v j).natAbs ≤ H) :
    Budget (raw H b i v) (25*scale ι H*b^2) (41*scale ι H*b^2) := by
  have ha := arguments_bound H i v hv
  have hc (j : ℕ) (_ : j ≤ formalDegree b) := (DivisionHeight.coeff_bound ι b j).deg
  have hs := DivisionHeight.sum_mass_interval ι b
  rw [DivisionHeight.weight, if_neg (Nat.not_even_iff_odd.mpr hb)] at hs
  have hr := homogeneous_bound ((genericCurve ι).preΨ' b).coeff (formalDegree b)
    _ _ hc hs ha.1 ha.2
  have hh := final_arithmetic _ _ _ (scale_ge_four i H) (two_degree_add_one hb)
  exact ((padding_bound ι H).mul hr).mono hh.1 hh.2

end Estimates

section Representative

/-- Integer polynomials in the curve coefficients and abscissas, indexed by
squarefree ordinate monomials. -/
def coefficients (H b : ℕ) (i : ι) (v : ι → ℤ) : Finset ι → scalars ι :=
  (coordinateBasis ι).repr (project ι (raw H b i v))

def representative (H b : ℕ) (i : ι) (v : ι → ℤ) : Ground ι :=
  assemble (coefficients H b i v)

theorem representative_reduced (H b : ℕ) (i : ι) (v : ι → ℤ) :
    Reduced (representative H b i v) := assemble_reduced _

theorem project_representative (H b : ℕ) (i : ι) (v : ι → ℤ) :
    project ι (representative H b i v) = project ι (raw H b i v) := assemble_repr _

theorem map_representative (H b : ℕ) (hb : Odd b) (i : ι) (v : ι → ℤ)
    (hv : ∑ j, (v j).natAbs ≤ H) :
    includeGround ι (representative H b i v) =
      delta ι ^ ((H+2)^2*b^2) * quotient i b v := by
  rw [← map_raw H b hb i v hv, includeGround, RingHom.comp_apply, RingHom.comp_apply,
    project_representative]

theorem represent_unique (H b : ℕ) (hb : Odd b) (i : ι) (v : ι → ℤ)
    (hv : ∑ j, (v j).natAbs ≤ H) {p : Ground ι} (hp : Reduced p)
    (he : includeGround ι p = delta ι ^ ((H+2)^2*b^2) * quotient i b v) :
    p = representative H b i v :=
  reduced_injective hp (representative_reduced _ _ _ _) (localization_injective ι
    (he.trans (map_representative H b hb i v hv).symm))

theorem basis_expansion (H b : ℕ) (hb : Odd b) (i : ι) (v : ι → ℤ)
    (hv : ∑ j, (v j).natAbs ≤ H) :
    (∑ I, includeGround ι (coefficients H b i v I) *
      ∏ j ∈ I, includeGround ι (genericY j)) =
      delta ι ^ ((H+2)^2*b^2) * quotient i b v := by
  have he := map_representative H b hb i v hv
  simpa only [representative, assemble, yMon_product, map_sum, map_mul, map_prod] using he

theorem representative_budget (H b : ℕ) (hb : Odd b) (i : ι) (v : ι → ℤ)
    (hv : ∑ j, (v j).natAbs ≤ H) :
    Budget (representative H b i v) (25*scale ι H*b^2) (41*scale ι H*b^2) := by
  obtain ⟨p, hp, hB, he⟩ := reduce_polynomial _ _ _ (raw_bound H b hb i v hv)
  have hproj := (Ideal.Quotient.eq.mpr he).trans (project_representative H b i v).symm
  exact reduced_injective hp (representative_reduced _ _ _ _) hproj ▸ hB

/-- Reading the weight of a monomial, including its ordinate factor,
and summing the absolute coefficient masses in the squarefree basis. -/
theorem coefficient_budget {H b : ℕ} {i : ι} {v : ι → ℤ} {d h : ℕ}
    (hp : Budget (representative H b i v) d h) :
    (∀ I, ∀ u ∈ (coefficients H b i v I : Ground ι).support,
      degWeight u + 2*I.card ≤ d) ∧
    (∑ I, absSum (coefficients H b i v I : Ground ι) * 8^(4*I.card)) ≤ 8^h :=
  ⟨assemble_degree _ hp, (assemble_mass _).symm.le.trans (Bound.size hp)⟩

theorem coefficient_degree {H b : ℕ} {i : ι} {v : ι → ℤ} {d h : ℕ}
    (hp : Budget (representative H b i v) d h) (I : Finset ι) :
    (coefficients H b i v I : Ground ι).totalDegree ≤ d := by
  have ht := (coefficient_budget hp).1 I
  exact Bound.totalDegree (p := (coefficients H b i v I : Ground ι))
    (n := mass (coefficients H b i v I : Ground ι))
    ⟨fun u hu => (Nat.le_add_right _ _).trans (ht u hu), le_rfl⟩

/-- The estimates in the actual free basis, with the scale s²(H+2)².
No additional hypothesis on the norm or on the degree of any division
polynomial is taken here. -/
theorem quotient_height (H b : ℕ) (hb : Odd b) (i : ι) (v : ι → ℤ)
    (hv : ∑ j, (v j).natAbs ≤ H) :
    (∑ I, includeGround ι (coefficients H b i v I) *
      ∏ j ∈ I, includeGround ι (genericY j)) =
      delta ι ^ ((H+2)^2*b^2) * quotient i b v ∧
    (∀ I, ∀ u ∈ (coefficients H b i v I : Ground ι).support,
      degWeight u + 2*I.card ≤ 25*(Fintype.card ι)^2*(H+2)^2*b^2) ∧
    (∑ I, absSum (coefficients H b i v I : Ground ι) * 8^(4*I.card)) ≤
      8^(41*(Fintype.card ι)^2*(H+2)^2*b^2) := by
  rw [mul_assoc 25, mul_assoc 41]
  exact ⟨basis_expansion H b hb i v hv, coefficient_budget (representative_budget H b hb i v hv)⟩

/-- The exact numerical targets in the manuscript also follow. -/
theorem manuscript_bounds (H b : ℕ) (hb : Odd b) (i : ι) (v : ι → ℤ)
    (hv : ∑ j, (v j).natAbs ≤ H) :
    ∃! p : Ground ι, Reduced p ∧
      Budget p (40*(Fintype.card ι)^2*(H+2)^2*b^2) (128*(Fintype.card ι)^2*(H+2)^2*b^2) ∧
      includeGround ι p = delta ι ^ ((H+2)^2*b^2) * quotient i b v := by
  refine ⟨representative H b i v, ⟨representative_reduced H b i v, ?_,
    map_representative H b hb i v hv⟩,
    fun _ h => represent_unique H b hb i v hv h.1 h.2.2⟩
  rw [mul_assoc 40, mul_assoc 128]
  exact (representative_budget H b hb i v hv).mono
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 25 ≤ 40)))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 41 ≤ 128)))

end Representative

section Specialization

omit [Fintype ι] [LinearOrder ι] in
theorem scalar_of_small_mass {p : Ground ι} (hm : mass p < 8^4) : p ∈ scalars ι := by
  intro v hv i
  by_contra hi
  have hs : Finsupp.single (.y i) 1 ≤ v := Finsupp.single_le_iff.mpr (by omega)
  have h := congrArg yWeight (tsub_add_cancel_of_le hs)
  have h₁ : yWeight (Finsupp.single (.y i) 1) = 1 := by
    rw [yWeight, Finsupp.weight_single, one_smul]; rfl
  rw [map_add, h₁] at h
  exact hm.not_ge ((eight_mono (by omega : 4 ≤ 4*yWeight v)).trans (lower_mass hv))

theorem groundD_scalar (ι : Type*) [Fintype ι] [LinearOrder ι] : groundD ι ∈ scalars ι := by
  have hx (i : ι) : genericX i ∈ scalars ι :=
    scalar_of_small_mass ((generic_x_bound i).size.trans_lt (by decide))
  have he (i : ι) : E (genericCurve ι) (genericX i) ∈ scalars ι :=
    scalar_of_small_mass ((generic_E_bound i).size.trans_lt (by decide))
  unfold groundD D pairProduct
  exact (scalars ι).mul_mem ((scalars ι).prod_mem (fun i _ => he i))
    ((scalars ι).prod_mem fun i _ => (scalars ι).prod_mem fun j _ =>
      (scalars ι).pow_mem ((scalars ι).sub_mem (hx j) (hx i)) 1)

/-- At index zero even the integral polynomial itself has the expected
form. There are no ordinate variables and no division by W₀. -/
theorem representative_zero (H : ℕ) (i : ι) {b : ℕ} (hb : Odd b) :
    representative H b i 0 = groundD ι ^ ((H+2)^2*b^2) * b := by
  symm
  apply represent_unique H b hb i 0 (by simp)
  · have hn : (b : Ground ι) ∈ scalars ι := by
      clear hb
      induction b with
      | zero => rw [Nat.cast_zero]; exact (scalars ι).zero_mem
      | succ k ih =>
        rw [Nat.cast_succ]
        exact (scalars ι).add_mem ih (scalars ι).one_mem
    have h := (scalars ι).mul_mem ((scalars ι).pow_mem (groundD_scalar ι) ((H+2)^2*b^2)) hn
    intro v hv j
    exact (h v hv j).le.trans (Nat.zero_le _)
  · rw [map_mul, map_pow, map_natCast, quotient_zero i hb]
    rfl

variable {R : Type*} [CommRing R]

theorem specialize_ground (W : WeierstrassCurve R) (x y : ι → R)
    (hpt : ∀ j, W.toAffine.Equation (x j) (y j)) (hD : IsUnit (D W x)) :
    (atOpenPoints W x y hpt hD).comp (includeGround ι) = JetHeight.eval W x y := by
  apply RingHom.ext
  intro p
  rw [RingHom.comp_apply, includeGround, RingHom.comp_apply, atOpenPoints_mk, atPoints_mk]

theorem specialize_delta (W : WeierstrassCurve R) (x y : ι → R)
    (hpt : ∀ j, W.toAffine.Equation (x j) (y j)) (hD : IsUnit (D W x)) :
    atOpenPoints W x y hpt hD (delta ι) = D W x := by
  change atOpenPoints W x y hpt hD
    (algebraMap (Coord ι) (OpenRing ι) (denominator ι)) = _
  rw [atOpenPoints_mk, atPoints_D]

theorem specialize_quotient (W : WeierstrassCurve R) (x y : ι → R)
    (hpt : ∀ j, W.toAffine.Equation (x j) (y j)) (hD : IsUnit (D W x))
    (i : ι) (b : ℕ) (v : ι → ℤ) :
    atOpenPoints W x y hpt hD (quotient i b v) =
      regular W (atOpenPoints W x y hpt hD ∘ signedValue) (axis i) (x i) b v := by
  rw [quotient, map_regular, curve, WeierstrassCurve.map_map, specialize_ground, eval_curve,
    xCoord, ← RingHom.comp_apply, specialize_ground, eval_x]

/-- The same integral polynomial specializes to every admissible
target, including when a shifted net value or the central one is zero. -/
theorem evaluate_representative (W : WeierstrassCurve R) (x y : ι → R)
    (hpt : ∀ j, W.toAffine.Equation (x j) (y j)) (hD : IsUnit (D W x))
    (H b : ℕ) (hb : Odd b) (i : ι) (v : ι → ℤ) (hv : ∑ j, (v j).natAbs ≤ H) :
    JetHeight.eval W x y (representative H b i v) =
      (D W x)^((H+2)^2*b^2) *
        regular W (atOpenPoints W x y hpt hD ∘ signedValue) (axis i) (x i) b v := by
  have h := congrArg (atOpenPoints W x y hpt hD) (map_representative H b hb i v hv)
  rwa [← RingHom.comp_apply, specialize_ground, map_mul, map_pow,
    specialize_delta, specialize_quotient] at h

theorem evaluate_at_zero (W : WeierstrassCurve R) (x y : ι → R)
    (hpt : ∀ j, W.toAffine.Equation (x j) (y j)) (hD : IsUnit (D W x))
    (H b : ℕ) (hb : Odd b) (i : ι) (v : ι → ℤ) (hv : ∑ j, (v j).natAbs ≤ H)
    (hz : atOpenPoints W x y hpt hD (signedValue v) = 0) :
    let w := atOpenPoints W x y hpt hD ∘ signedValue
    JetHeight.eval W x y (representative H b i v) =
      (D W x)^((H+2)^2*b^2) *
        (b * (-(w (v+axis i) * w (v-axis i))) ^ formalDegree b) := by
  have h := congrArg (atOpenPoints W x y hpt hD) (map_representative H b hb i v hv)
  rwa [← RingHom.comp_apply, specialize_ground, map_mul, map_pow,
    specialize_delta, special_zero _ i hb v hz] at h

end Specialization

section Products

/-- A scaled integral representative, before or after reducing the
ordinate squares. Its two bounds are linear in the denominator exponent. -/
def HasLift (z : OpenRing ι) (e : ℕ) : Prop :=
  ∃ p : Ground ι, Budget p (25*(Fintype.card ι)^2*e) (41*(Fintype.card ι)^2*e) ∧
    includeGround ι p = delta ι ^ e * z

theorem net_lift (H : ℕ) (v : ι → ℤ) (hv : ∑ j, (v j).natAbs ≤ H) :
    HasLift (signedValue v) (H^2) := by
  exact ⟨clearedNet H v, (net_budget H v hv).mono
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 24 ≤ 25)))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 40 ≤ 41))),
    map_net H v hv⟩

theorem quotient_lift (H b : ℕ) (hb : Odd b) (i : ι) (v : ι → ℤ)
    (hv : ∑ j, (v j).natAbs ≤ H) :
    HasLift (quotient i b v) ((H+2)^2*b^2) := by
  refine ⟨raw H b i v, ?_, map_raw H b hb i v hv⟩
  simpa only [scale, mul_assoc] using raw_bound H b hb i v hv

theorem HasLift.mul {x y : OpenRing ι} {a b : ℕ} (hx : HasLift x a) (hy : HasLift y b) :
    HasLift (x*y) (a+b) := by
  obtain ⟨p, hp, he⟩ := hx
  obtain ⟨q, hq, hf⟩ := hy
  refine ⟨p*q, ?_, ?_⟩
  · simpa only [mul_add] using hp.mul hq
  · rw [map_mul, he, hf, pow_add, mul_mul_mul_comm]

theorem HasLift.prod {α : Type*} (s : Finset α) (z : α → OpenRing ι) (e : α → ℕ)
    (h : ∀ j ∈ s, HasLift (z j) (e j)) : HasLift (∏ j ∈ s, z j) (∑ j ∈ s, e j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact ⟨1, by simpa using (Budget.one (ι := ι)), by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem HasLift.normal {z : OpenRing ι} {e : ℕ} (h : HasLift z e) :
    ∃! p : Ground ι, Reduced p ∧
      Budget p (25*(Fintype.card ι)^2*e) (41*(Fintype.card ι)^2*e) ∧
      includeGround ι p = delta ι ^ e * z := by
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨q, hq, hb, hr⟩ := reduce_polynomial _ _ _ hp
  have hm : includeGround ι q = delta ι ^ e * z := by
    rw [← he, includeGround, RingHom.comp_apply, RingHom.comp_apply,
      show project ι q = project ι p from Ideal.Quotient.eq.mpr hr]
  exact ⟨q, ⟨hq, hb, hm⟩, fun t ht => reduced_injective ht.1 hq
    (localization_injective ι (ht.2.2.trans hm.symm))⟩

/-- A common normalization for a product of net and regular quotient
values. Both factor sets can be empty. No individual value needs to be
invertible or even nonzero. -/
theorem mixed_product {α β : Type*} (s : Finset α) (t : Finset β)
    (v : α → ι → ℤ) (w : β → ι → ℤ) (i : ι) (b : β → ℕ) (H : ℕ)
    (hv : ∀ a ∈ s, ∑ j, (v a j).natAbs ≤ H)
    (hw : ∀ a ∈ t, ∑ j, (w a j).natAbs ≤ H) (hb : ∀ a ∈ t, Odd (b a)) :
    let e := s.card * H^2 + (H+2)^2 * ∑ a ∈ t, b a ^ 2
    ∃! p : Ground ι, Reduced p ∧
      Budget p (25*(Fintype.card ι)^2*e) (41*(Fintype.card ι)^2*e) ∧
      includeGround ι p = delta ι ^ e *
        ((∏ a ∈ s, signedValue (v a)) * ∏ a ∈ t, quotient i (b a) (w a)) := by
  have hn := HasLift.prod s (fun a => signedValue (v a)) (fun _ => H^2)
    (fun a ha => net_lift H _ (hv a ha))
  have hq := HasLift.prod t (fun a => quotient i (b a) (w a)) (fun a => (H+2)^2*b a^2)
    (fun a ha => quotient_lift H _ (hb a ha) i _ (hw a ha))
  rw [sum_const, smul_eq_mul] at hn
  rw [← mul_sum] at hq
  exact (hn.mul hq).normal

end Products

end ECIdentity.JetQuotient

end

#print axioms ECIdentity.JetQuotient.axis_size
#print axioms ECIdentity.JetQuotient.shift_bounds
#print axioms ECIdentity.JetQuotient.map_net
#print axioms ECIdentity.JetQuotient.net_budget
#print axioms ECIdentity.JetQuotient.map_numerator
#print axioms ECIdentity.JetQuotient.map_raw
#print axioms ECIdentity.JetQuotient.axis_ne_zero
#print axioms ECIdentity.JetQuotient.single_factors
#print axioms ECIdentity.JetQuotient.single_determinant
#print axioms ECIdentity.JetQuotient.signed_one_support
#print axioms ECIdentity.JetQuotient.signed_axis
#print axioms ECIdentity.JetQuotient.signed_neg_axis
#print axioms ECIdentity.JetQuotient.quotient_zero
#print axioms ECIdentity.JetQuotient.special_zero
#print axioms ECIdentity.JetQuotient.scale_pos
#print axioms ECIdentity.JetQuotient.groundD_budget
#print axioms ECIdentity.JetQuotient.padding_bound
#print axioms ECIdentity.JetQuotient.net_scaled_bound
#print axioms ECIdentity.JetQuotient.subtract_bound
#print axioms ECIdentity.JetQuotient.arguments_bound
#print axioms ECIdentity.JetQuotient.homogeneous_degree
#print axioms ECIdentity.JetQuotient.homogeneous_bound
#print axioms ECIdentity.JetQuotient.scale_ge_four
#print axioms ECIdentity.JetQuotient.final_arithmetic
#print axioms ECIdentity.JetQuotient.raw_bound
#print axioms ECIdentity.JetQuotient.representative_reduced
#print axioms ECIdentity.JetQuotient.project_representative
#print axioms ECIdentity.JetQuotient.map_representative
#print axioms ECIdentity.JetQuotient.represent_unique
#print axioms ECIdentity.JetQuotient.basis_expansion
#print axioms ECIdentity.JetQuotient.representative_budget
#print axioms ECIdentity.JetQuotient.coefficient_budget
#print axioms ECIdentity.JetQuotient.coefficient_degree
#print axioms ECIdentity.JetQuotient.quotient_height
#print axioms ECIdentity.JetQuotient.manuscript_bounds
#print axioms ECIdentity.JetQuotient.scalar_of_small_mass
#print axioms ECIdentity.JetQuotient.groundD_scalar
#print axioms ECIdentity.JetQuotient.representative_zero
#print axioms ECIdentity.JetQuotient.specialize_ground
#print axioms ECIdentity.JetQuotient.specialize_delta
#print axioms ECIdentity.JetQuotient.specialize_quotient
#print axioms ECIdentity.JetQuotient.evaluate_representative
#print axioms ECIdentity.JetQuotient.evaluate_at_zero
#print axioms ECIdentity.JetQuotient.net_lift
#print axioms ECIdentity.JetQuotient.quotient_lift
#print axioms ECIdentity.JetQuotient.HasLift.mul
#print axioms ECIdentity.JetQuotient.HasLift.prod
#print axioms ECIdentity.JetQuotient.HasLift.normal
#print axioms ECIdentity.JetQuotient.mixed_product
