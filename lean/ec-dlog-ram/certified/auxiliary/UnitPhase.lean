import ThetaCoefficientBits
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite rational approximations to the unit phases

`unitPhasePair P a` uses rational reduction modulo one, the arctangent
sums in `PiSeries.approx (P+1)`, and P+33 exponential terms. Its two
coordinates are given by executable rational operations. `unitPhase`
embeds this pair into the Gaussian-rational field of the moment formulas.
`unitPhase_error` proves absolute error at most 2^(-P), including P = 0.
The only floor in the calculation is taken on a rational input.

For denominator at most 2^H, `unitPhase_size` bounds one positive
denominator and the corresponding Gaussian integer numerator by
2^(unitPhaseBits P H). The same denominator clears all finite powers and
partial sums. `unitPhasePair_size` also bounds the reduced fractions.
`StateGrid.reference_angle` and `StateGrid.angle_approximation` connect
these estimates to the reference phases at every integral lattice point.
The bit-size statements bound the listed values and the finite series
length. They do not specify a cost model for rational arithmetic.
-/

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Moment
open scoped BigOperators Real

/-! ## Finite rational formula -/

/-- Reduction to [0,1) on rational input. -/
def phaseFraction (a : ℚ) : ℚ := a - ⌊a⌋

def phaseCoefficient (P : ℕ) (a : ℚ) : ℚ :=
  2 * PiSeries.approx (P+1) * phaseFraction a

/-- Coordinates of the j-th power of ib, using rational arithmetic. -/
def phasePower (b : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1,0)
  | j+1 =>
    let z := phasePower b j
    (-b * z.2, b * z.1)

/-- Rational real and imaginary parts of the n-term exponential polynomial. -/
def phasePartial (b : ℚ) (n : ℕ) : ℚ × ℚ :=
  ∑ j ∈ Finset.range n, ((phasePower b j).1 / (j.factorial:ℚ),
    (phasePower b j).2 / (j.factorial:ℚ))

def phaseTerms (P : ℕ) := P+33

def unitPhasePair (P : ℕ) (a : ℚ) : ℚ × ℚ :=
  phasePartial (phaseCoefficient P a) (phaseTerms P)


noncomputable def gaussianUnit : GaussianQ := ⟨Complex.I,by
  refine ⟨1,by decide,⟨0,1⟩,?_⟩
  change ((⟨0,1⟩ : GaussianInt) : ℂ) = _
  simp [GaussianInt.toComplex_def']⟩

noncomputable def embedPair : (ℚ × ℚ) →+ GaussianQ where
  toFun x := (x.1:GaussianQ) + (x.2:GaussianQ) * gaussianUnit
  map_zero' := by simp
  map_add' x y := by simp;ring

/-- The Gaussian-rational output, specified by its finite rational pair. -/
noncomputable def unitPhase (P : ℕ) (a : ℚ) : GaussianQ := embedPair (unitPhasePair P a)

lemma pair_formula (x : ℚ × ℚ) :
    embed (embedPair x) = (x.1:ℂ)+(x.2:ℂ)*Complex.I := by
  change embed ((x.1:GaussianQ) + (x.2:GaussianQ)*gaussianUnit) = _
  rw [map_add,map_mul,map_ratCast,map_ratCast]
  rfl

lemma power_formula (b : ℚ) (j : ℕ) :
    embed (embedPair (phasePower b j)) = ((b:ℂ)*Complex.I)^j := by
  induction j with
  | zero => simp [pair_formula,phasePower]
  | succ j ih =>
    rw [pow_succ,← ih,pair_formula,pair_formula,phasePower]
    dsimp only
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

lemma partial_formula (b : ℚ) (n : ℕ) :
    embed (embedPair (phasePartial b n)) =
      ∑ j ∈ Finset.range n, ((b:ℂ)*Complex.I)^j / (j.factorial:ℂ) := by
  rw [phasePartial,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← power_formula,pair_formula,pair_formula]
  dsimp only
  push_cast
  ring

lemma unitPhase_formula (P : ℕ) (a : ℚ) :
    embed (unitPhase P a) = ∑ j ∈ Finset.range (phaseTerms P),
      ((phaseCoefficient P a:ℂ)*Complex.I)^j / (j.factorial:ℂ) :=
  partial_formula _ _

lemma phaseFraction_mem (a : ℚ) :
    0 ≤ (phaseFraction a:ℝ) ∧ (phaseFraction a:ℝ) < 1 := by
  have hl : 0 ≤ phaseFraction a := sub_nonneg.mpr (Int.floor_le a)
  have hu : phaseFraction a < 1 := by unfold phaseFraction; linarith [Int.lt_floor_add_one a]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

lemma phaseFraction_eq (a : ℚ) :
    E (((phaseFraction a:ℝ):ℂ)) = E ((a:ℝ):ℂ) := by
  rw [phaseFraction,Rat.cast_sub,Rat.cast_intCast,Complex.ofReal_sub,Complex.ofReal_intCast,
    E_sub_int]

lemma phaseCoefficient_bound (P : ℕ) (a : ℚ) :
    ‖(phaseCoefficient P a:ℂ)*Complex.I‖ ≤ 8 := by
  obtain ⟨hl,hu,_⟩ := PiSeries.spec (P+1)
  obtain ⟨h₁,h₂⟩ := phaseFraction_mem a
  rw [norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_ratCast,Complex.norm_real,
    Real.norm_eq_abs,phaseCoefficient]
  push_cast
  rw [abs_of_nonneg (by positivity)]
  nlinarith

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Moment
open scoped BigOperators Real

/-! ## The two error contributions -/

lemma phase_exp (a : ℚ) : E ((a:ℝ):ℂ) =
    Complex.exp (((2*π*(phaseFraction a:ℝ):ℝ):ℂ)*Complex.I) := by
  rw [← phaseFraction_eq,E]
  congr 1
  push_cast
  ring

lemma phase_pi_error (P : ℕ) (a : ℚ) :
    ‖E ((a:ℝ):ℂ) - Complex.exp ((phaseCoefficient P a:ℂ)*Complex.I)‖ ≤
      1/(2:ℝ)^(P+1) := by
  rw [phase_exp,← Complex.ofReal_ratCast]
  apply (exp_lipschitz (by simp) (by simp)).trans
  rw [← sub_mul,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,phaseCoefficient]
  push_cast
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨hl,hu⟩ := phaseFraction_mem a
  rw [abs_of_nonneg hl]
  apply (mul_le_of_le_one_right (by positivity) hu.le).trans
  have he := PiSeries.error_bound (P+1)
  have hd : 1/(2:ℝ)^(50*(P+1)) ≤ 1/(2:ℝ)^(P+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith [abs_nonneg (π - (PiSeries.approx (P+1):ℝ))]

lemma exp_sixteen : Real.exp 16 ≤ (2:ℝ)^32 := by
  have hh : Real.exp 1 ≤ (2:ℝ)^2 := by linarith [Real.exp_one_lt_three]
  calc
    _ = (Real.exp 1)^16 := by rw [← Real.exp_nat_mul];norm_num
    _ ≤ ((2:ℝ)^2)^16 := pow_le_pow_left₀ (Real.exp_nonneg _) hh _
    _ = _ := by rw [← pow_mul]

lemma unit_tail (P : ℕ) (a : ℚ) :
    ‖Complex.exp ((phaseCoefficient P a:ℂ)*Complex.I) - embed (unitPhase P a)‖ ≤
      1/(2:ℝ)^(P+1) := by
  rw [unitPhase_formula]
  apply (Moment.exp_tail _ _).trans
  have ht : Real.exp (2 * ‖(phaseCoefficient P a:ℂ)*Complex.I‖) ≤ (2:ℝ)^32 :=
    (Real.exp_le_exp.mpr (by linarith [phaseCoefficient_bound P a])).trans exp_sixteen
  refine (div_le_div_of_nonneg_right ht (by positivity)).trans ?_
  rw [show phaseTerms P = 32 + (P+1) by unfold phaseTerms;omega,pow_add]
  exact le_of_eq (by field_simp)

theorem unitPhase_error (P : ℕ) (a : ℚ) :
    ‖E ((a:ℝ):ℂ) - embed (unitPhase P a)‖ ≤ 1/(2:ℝ)^P := by
  have h₁ := phase_pi_error P a
  have h₂ := unit_tail P a
  rw [← dist_eq_norm_sub] at h₁ h₂ ⊢
  apply (dist_triangle _ _ _).trans
  apply (add_le_add h₁ h₂).trans
  rw [pow_succ]
  exact le_of_eq (by field_simp;ring)

theorem unitPhase_norm (P : ℕ) (a : ℚ) : ‖embed (unitPhase P a)‖ ≤ 2 := by
  have h := unitPhase_error P a
  have h₁ : ‖E ((a:ℝ):ℂ)‖ = 1 := by rw [E_real,Duplication.wave_norm]
  have h₂ : 1/(2:ℝ)^P ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  have h₃ := norm_le_norm_sub_add (embed (unitPhase P a)) (E ((a:ℝ):ℂ))
  rw [norm_sub_rev,h₁] at h₃
  linarith

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Moment
open scoped BigOperators Real

/-! ## Bit bounds for the finite powers and all partial sums -/

def phaseInputDen (P : ℕ) (a : ℚ) := (PiSeries.approx (P+1)).den * a.den

def phaseOutputDen (P : ℕ) (a : ℚ) :=
  (phaseInputDen P a)^(phaseTerms P) * (phaseTerms P).factorial

def unitPhaseBits (P H : ℕ) :=
  let n := phaseTerms P
  (piDenBits (P+1)+H)*n + n*n + (3*n+32)

lemma phaseInput_cleared (P : ℕ) (a : ℚ) :
    ((phaseInputDen P a:ℕ):ℂ) * ((phaseCoefficient P a:ℂ)*Complex.I) ∈
      GaussianInt.toComplex.range := by
  have hf : Grid a.den (phaseFraction a:ℝ) := by
    rw [phaseFraction,Rat.cast_sub,Rat.cast_intCast]
    exact (rational_grid a).sub (Grid.integer _ _)
  have hb : Grid (phaseInputDen P a) (phaseCoefficient P a:ℝ) := by
    rw [phaseCoefficient,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,mul_assoc,two_mul]
    have hh := (rational_grid (PiSeries.approx (P+1))).mul hf
    exact hh.add hh
  apply ComplexGrid.integral
  rw [ComplexGrid,← Complex.ofReal_ratCast,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero]
  exact ⟨Grid.zero _,hb⟩

lemma phaseOutput_pos (P : ℕ) (a : ℚ) : 0 < phaseOutputDen P a :=
  Nat.mul_pos (pow_pos (Nat.mul_pos (Rat.den_pos _) a.den_pos) _) (Nat.factorial_pos _)

lemma phaseOutput_size (P H : ℕ) (a : ℚ) (ha : a.den ≤ 2^H) :
    phaseOutputDen P a ≤ 2^((piDenBits (P+1)+H)*phaseTerms P + phaseTerms P*phaseTerms P) := by
  have hd : phaseInputDen P a ≤ 2^(piDenBits (P+1) + H) := by
    rw [pow_add]
    exact Nat.mul_le_mul (PiSeries.size_bound (P+1)).2.le ha
  rw [phaseOutputDen,pow_add,pow_mul,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hd _)
    ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))

lemma phaseOutput_clears_power (P : ℕ) (a : ℚ) {j : ℕ} (hj : j ≤ phaseTerms P) :
    (phaseOutputDen P a:ℂ) * (((phaseCoefficient P a:ℂ)*Complex.I)^j) ∈
      GaussianInt.toComplex.range := by
  let d := phaseInputDen P a
  let z := (phaseCoefficient P a:ℂ)*Complex.I
  have he : phaseOutputDen P a = d^(phaseTerms P-j)*(phaseTerms P).factorial*d^j := by
    unfold phaseOutputDen d
    rw [mul_right_comm,← pow_add,Nat.sub_add_cancel hj]
  rw [he,Nat.cast_mul,mul_assoc,Nat.cast_pow,← mul_pow]
  exact GaussianInt.toComplex.range.mul_mem (natCast_mem _ _)
    (GaussianInt.toComplex.range.pow_mem (phaseInput_cleared P a) j)

lemma phaseOutput_clears_term (P : ℕ) (a : ℚ) {j : ℕ} (hj : j ≤ phaseTerms P) :
    (phaseOutputDen P a:ℂ) * (((phaseCoefficient P a:ℂ)*Complex.I)^j / (j.factorial:ℂ)) ∈
      GaussianInt.toComplex.range := by
  let d := phaseInputDen P a
  obtain ⟨m,hm⟩ := Nat.factorial_dvd_factorial hj
  have he : phaseOutputDen P a = (d^(phaseTerms P-j)*m*d^j)*j.factorial := by
    unfold phaseOutputDen d
    rw [hm,mul_right_comm _ m,← pow_add,Nat.sub_add_cancel hj]
    ring
  have hn : (j.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [he,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ hn,Nat.cast_mul,mul_assoc,Nat.cast_pow,
    ← mul_pow]
  exact GaussianInt.toComplex.range.mul_mem (natCast_mem _ _)
    (GaussianInt.toComplex.range.pow_mem (phaseInput_cleared P a) j)

lemma phaseOutput_clears_sum (P : ℕ) (a : ℚ) {n : ℕ} (hn : n ≤ phaseTerms P) :
    (phaseOutputDen P a:ℂ) * embed (embedPair (phasePartial (phaseCoefficient P a) n)) ∈
      GaussianInt.toComplex.range := by
  rw [partial_formula,Finset.mul_sum]
  exact GaussianInt.toComplex.range.sum_mem (fun j hj =>
    phaseOutput_clears_term _ _ ((Finset.mem_range.mp hj).le.trans hn))

lemma phasePartial_norm (P : ℕ) (a : ℚ) (n : ℕ) :
    ‖embed (embedPair (phasePartial (phaseCoefficient P a) n))‖ ≤ (2:ℝ)^32 := by
  rw [partial_formula]
  apply (norm_sum_le _ _).trans
  simp only [norm_div,norm_pow,Complex.norm_natCast]
  exact ((Real.sum_le_exp_of_nonneg (norm_nonneg _) n).trans
    (Real.exp_le_exp.mpr (by linarith [phaseCoefficient_bound P a]))).trans exp_sixteen

lemma phaseOutput_entry {P H : ℕ} {a : ℚ} (ha : a.den ≤ 2^H) {z : ℂ}
    (hz : (phaseOutputDen P a:ℂ) * z ∈ GaussianInt.toComplex.range)
    (hb : ‖z‖ ≤ (2:ℝ)^(3*phaseTerms P+32)) :
    ClearedEntry (phaseOutputDen P a) (unitPhaseBits P H) z := by
  refine ⟨hz,?_⟩
  rw [norm_mul,Complex.norm_natCast,unitPhaseBits,pow_add]
  exact mul_le_mul (by exact_mod_cast phaseOutput_size P H a ha) hb (norm_nonneg _) (by positivity)

theorem phasePower_size (P H : ℕ) (a : ℚ) (ha : a.den ≤ 2^H)
    {j : ℕ} (hj : j ≤ phaseTerms P) :
    ClearedEntry (phaseOutputDen P a) (unitPhaseBits P H)
      (embed (embedPair (phasePower (phaseCoefficient P a) j))) := by
  rw [power_formula]
  apply phaseOutput_entry ha (phaseOutput_clears_power P a hj)
  rw [norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) (phaseCoefficient_bound P a) j).trans
  rw [show (8:ℝ)=2^3 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem phasePartial_size (P H : ℕ) (a : ℚ) (ha : a.den ≤ 2^H)
    {n : ℕ} (hn : n ≤ phaseTerms P) :
    ClearedEntry (phaseOutputDen P a) (unitPhaseBits P H)
      (embed (embedPair (phasePartial (phaseCoefficient P a) n))) :=
  phaseOutput_entry ha (phaseOutput_clears_sum P a hn)
    ((phasePartial_norm P a n).trans (pow_le_pow_right₀ (by norm_num) (by omega)))

theorem unitPhase_size (P H : ℕ) (a : ℚ) (ha : a.den ≤ 2^H) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(unitPhaseBits P H) ∧
      ClearedEntry d (unitPhaseBits P H) (embed (unitPhase P a)) :=
  ⟨phaseOutputDen P a,phaseOutput_pos P a,
    (phaseOutput_size P H a ha).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)),
    phasePartial_size P H a ha le_rfl⟩

end BinaryEC.ThetaBox

namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Moment
open scoped BigOperators Real

/-! ## Reduced fractions and application to the reference angle -/

theorem pair_fractions {x : ℚ × ℚ} {d H : ℕ} (hd : 0 < d) (hD : d ≤ 2^H)
    (h : ClearedEntry d H (embed (embedPair x))) :
    FractionBits x.1 H ∧ FractionBits x.2 H := by
  obtain ⟨⟨⟨a,b⟩,he⟩,hn⟩ := h
  change ((⟨a,b⟩:GaussianInt):ℂ) = _ at he
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  rw [← he] at hn
  have ha := (Complex.abs_re_le_norm _).trans hn
  have hb := (Complex.abs_im_le_norm _).trans hn
  rw [GaussianInt.re_toComplex] at ha
  rw [GaussianInt.im_toComplex] at hb
  rw [GaussianInt.re_toComplex,pair_formula,← Complex.ofReal_ratCast,
    ← Complex.ofReal_ratCast] at hr
  rw [GaussianInt.im_toComplex,pair_formula,← Complex.ofReal_ratCast,
    ← Complex.ofReal_ratCast] at hi
  exact ⟨fraction_bits hd hD (by simpa [Complex.mul_re] using hr.symm) ha,
    fraction_bits hd hD (by simpa [Complex.mul_im] using hi.symm) hb⟩

theorem unitPhasePair_size (P H : ℕ) (a : ℚ) (ha : a.den ≤ 2^H) :
    FractionBits (unitPhasePair P a).1 (unitPhaseBits P H) ∧
    FractionBits (unitPhasePair P a).2 (unitPhaseBits P H) := by
  obtain ⟨_,hd,hD,h⟩ := unitPhase_size P H a ha
  exact pair_fractions hd hD h

theorem phaseFraction_size {a : ℚ} {d H : ℕ} (hd : 0 < d) (hD : d ≤ 2^H)
    (hg : Grid d (a:ℝ)) : FractionBits (phaseFraction a) H := by
  have hm : Grid d (phaseFraction a:ℝ) := by
    rw [phaseFraction,Rat.cast_sub,Rat.cast_intCast]
    exact hg.sub (Grid.integer _ _)
  obtain ⟨hl,hu⟩ := phaseFraction_mem a
  have hb : |(phaseFraction a:ℝ)| ≤ (2:ℝ)^0 := by rw [abs_of_nonneg hl,pow_zero];exact hu.le
  exact hm.fraction hd hD hb rfl

/-- The rational representative needs only the denominator bound, even
when the input has a large integral part. Its reduction is performed in ℚ. -/
theorem Grid.reduced_phase {x : ℝ} {d H : ℕ} (hg : Grid d x) (hd : 0 < d) (hD : d ≤ 2^H) :
    ∃ a : ℚ, 0 ≤ a ∧ a < 1 ∧ FractionBits a H ∧ E ((a:ℝ):ℂ) = E x := by
  obtain ⟨q,rfl⟩ := hg.rational hd
  obtain ⟨hl,hu⟩ := phaseFraction_mem q
  exact ⟨phaseFraction q,by exact_mod_cast hl,by exact_mod_cast hu,
    phaseFraction_size hd hD hg,phaseFraction_eq q⟩

theorem Grid.unit_approximation {x : ℝ} {d H : ℕ} (hg : Grid d x)
    (hd : 0 < d) (hD : d ≤ 2^H) (P : ℕ) :
    ∃ a : ℚ, 0 ≤ a ∧ a < 1 ∧ FractionBits a H ∧ E ((a:ℝ):ℂ) = E x ∧
    ‖E x - embed (unitPhase P a)‖ ≤ 1/(2:ℝ)^P ∧
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^(unitPhaseBits P H) ∧
      ClearedEntry D (unitPhaseBits P H) (embed (unitPhase P a)) := by
  obtain ⟨a,hl,hu,hb,he⟩ := hg.reduced_phase hd hD
  exact ⟨a,hl,hu,hb,he,by rw [← he];exact unitPhase_error P a,unitPhase_size P H a hb.2⟩

def angleBits (D W : ℕ) := 1+(D+(W+D))

theorem StateGrid.reference_angle {ι : Type*} [Fintype ι]
    {p : ThetaPoisson.State ι} {T : Matrix ι ι ℂ} {d D W : ℕ} (hp : StateGrid d p)
    (hd : 0 < d) (hD : d ≤ 2^D) (ht : Shared T W) :
    ∃ e : ℕ, 0 < e ∧ e ≤ 2^(angleBits D W) ∧ ∀ y, Grid e (ThetaPoisson.angle T p y) := by
  obtain ⟨w,hw,hW,hg⟩ := ht.grid
  refine ⟨phaseDen d w,by unfold phaseDen; positivity,?_,hp.angle hg⟩
  simp only [phaseDen,angleBits,pow_add,pow_one]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hD (Nat.mul_le_mul hW hD))

theorem StateGrid.angle_approximation {ι : Type*} [Fintype ι]
    {p : ThetaPoisson.State ι} {T : Matrix ι ι ℂ} {d D W : ℕ} (hp : StateGrid d p)
    (hd : 0 < d) (hD : d ≤ 2^D) (ht : Shared T W) (P : ℕ) (y : ι → ℤ) :
    let H := angleBits D W
    ∃ a : ℚ, 0 ≤ a ∧ a < 1 ∧ FractionBits a H ∧ E ((a:ℝ):ℂ) = E (ThetaPoisson.angle T p y) ∧
    ‖E (ThetaPoisson.angle T p y) - embed (unitPhase P a)‖ ≤ 1/(2:ℝ)^P ∧
    ∃ e : ℕ, 0 < e ∧ e ≤ 2^(unitPhaseBits P H) ∧
      ClearedEntry e (unitPhaseBits P H) (embed (unitPhase P a)) := by
  obtain ⟨e,he,hE,hg⟩ := hp.reference_angle hd hD ht
  exact (hg y).unit_approximation he hE P

end BinaryEC.ThetaBox
