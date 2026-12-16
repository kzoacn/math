import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Order.Round
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

/-!
# Finite Fourier averaging and exact coefficient extraction

The phases are arbitrary integers on a finite set. In particular the
identities also cover negative values and integer-valued polynomials
written with rational coefficients. The errors below are absolute errors
on each of the two input sums, before exact multiplication and averaging.
Their evaluation costs and the production of the approximations are
separate questions.

The finite field section proves the univariate and bivariate coefficient
selectors. Their degree bounds are imposed before truncation.

Checked with Lean 4.30.0-rc2 using
`lean -DwarningAsError=true formal/ECIdentity/Fourier.lean`.
All 19 public theorem audits below report only `propext`,
`Classical.choice`, and `Quot.sound`.
-/

namespace ECIdentity.Fourier

noncomputable section

variable {ι : Type*} {m : ℕ} {ζ : ℂ} {s : Finset ι} {P : ι → ℤ} {f : ℕ → ℤ}

/-- The two exponents are representatives in a complete residue system. -/
theorem orthogonality {K : Type*} [Field K] {ξ : K} {i j : ℕ}
    (hξ : IsPrimitiveRoot ξ m) (hi : i < m) (hj : j < m) :
    (∑ h ∈ range m, ((ξ ^ j)⁻¹) ^ h * (ξ ^ i) ^ h) =
      if i = j then (m : K) else 0 := by
  have hj' := pow_ne_zero j (hξ.ne_zero (by omega))
  simp_rw [← mul_pow]
  split_ifs with hij
  · subst i
    simp [inv_mul_cancel₀ hj']
  · have hne : (ξ ^ j)⁻¹ * ξ ^ i ≠ 1 :=
      fun h => hij (hξ.pow_inj hi hj ((inv_mul_eq_one₀ hj').mp h).symm)
    have hp (n : ℕ) : (ξ ^ n) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hne)
    rw [geom_sum_mul, mul_pow, inv_pow, hp j, hp i, inv_one, one_mul, sub_self]

/-- Nonnegative residue, including for negative phases. -/
def residue (m : ℕ) (z : ℤ) : ℕ := (z % (m : ℤ)).toNat

theorem residue_lt (hm : 0 < m) (z : ℤ) : residue m z < m := by
  have hp : 0 < (m : ℤ) := by exact_mod_cast hm
  exact (Int.toNat_lt (Int.emod_nonneg z hp.ne')).mpr (Int.emod_lt_of_pos z hp)

theorem pow_residue {K : Type*} [Field K] {ξ : K} (hm : 0 < m)
    (hξ : IsPrimitiveRoot ξ m) (z : ℤ) : ξ ^ residue m z = ξ ^ z := by
  have hp : 0 < (m : ℤ) := by exact_mod_cast hm
  unfold residue
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hp.ne')]
  conv_rhs => rw [← Int.emod_add_mul_ediv z (m : ℤ)]
  rw [zpow_add₀ (hξ.ne_zero hm.ne'), zpow_mul, zpow_natCast, hξ.pow_eq_one, one_zpow, mul_one]

/-- The integer coefficient table evaluated against the negative character. -/
def weight (m : ℕ) (ζ : ℂ) (f : ℕ → ℤ) (h : ℕ) : ℂ :=
  ∑ j ∈ range m, (f j : ℂ) * ((ζ ^ j)⁻¹) ^ h

/-- The positive character summed over the finite domain. -/
def phase (ζ : ℂ) (s : Finset ι) (P : ι → ℤ) (h : ℕ) : ℂ :=
  ∑ x ∈ s, (ζ ^ P x) ^ h

def average (m : ℕ) (A B : ℕ → ℂ) : ℂ :=
  (∑ h ∈ range m, A h * B h) / (m : ℂ)

/-- Fourier inversion before summing over the domain. -/
theorem inversion (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (f : ℕ → ℤ) (z : ℤ) :
    (∑ h ∈ range m, weight m ζ f h * (ζ ^ z) ^ h) =
      (f (residue m z) : ℂ) * (m : ℂ) := by
  simp_rw [weight, sum_mul, mul_assoc, ← pow_residue hm hζ z]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have hi := residue_lt hm z
  rw [sum_eq_single_of_mem (residue m z) (mem_range.mpr hi)]
  · rw [orthogonality hζ hi hi, if_pos rfl]
  · intro j hj hji
    rw [orthogonality hζ hi (mem_range.mp hj), if_neg (Ne.symm hji), mul_zero]

/-- Equality in the complex numbers, with the exact integer on the right. -/
theorem scalar_identity (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m)
    (s : Finset ι) (P : ι → ℤ) (f : ℕ → ℤ) :
    average m (weight m ζ f) (phase ζ s P) =
      ((∑ x ∈ s, f (residue m (P x)) : ℤ) : ℂ) := by
  unfold average
  apply (div_eq_iff (Nat.cast_ne_zero.mpr hm.ne' : (m : ℂ) ≠ 0)).mpr
  simp_rw [phase, mul_sum]
  rw [sum_comm, Int.cast_sum, sum_mul]
  exact sum_congr rfl fun x _ => inversion hm hζ f (P x)

variable {ℓ L D : ℕ}

/-- A bound on the absolute value of each table entry suffices. -/
theorem norm_weight (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (hℓ : m ≤ ℓ)
    (hf : ∀ j < m, |f j| ≤ (ℓ : ℤ)) (h : ℕ) : ‖weight m ζ f h‖ ≤ (ℓ : ℝ) ^ 2 := by
  unfold weight
  calc
    _ ≤ ∑ _j ∈ range m, (ℓ : ℝ) := by
      refine norm_sum_le_of_le _ fun j hj => ?_
      rw [norm_mul, norm_pow, norm_inv, norm_pow, hζ.norm'_eq_one hm.ne',
        one_pow, inv_one, one_pow, mul_one, Complex.norm_intCast]
      exact_mod_cast hf j (mem_range.mp hj)
    _ = (m : ℝ) * ℓ := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (ℓ : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ) (by positivity)

theorem norm_phase (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m)
    (s : Finset ι) (P : ι → ℤ) (h : ℕ) : ‖phase ζ s P h‖ ≤ (s.card : ℝ) := by
  unfold phase
  calc
    _ ≤ ∑ _x ∈ s, (1 : ℝ) := by
      refine norm_sum_le_of_le _ fun x _ => ?_
      rw [norm_pow, norm_zpow, hζ.norm'_eq_one hm.ne', one_zpow, one_pow]
    _ = (s.card : ℝ) := by simp

/-- Include the product of the two perturbations, even when both
input approximations err simultaneously. -/
theorem product_error {a b a' b' : ℂ} {u v ε : ℝ}
    (ha : ‖a‖ ≤ u) (hb : ‖b‖ ≤ v) (ha' : ‖a' - a‖ ≤ ε) (hb' : ‖b' - b‖ ≤ ε) :
    ‖a' * b' - a * b‖ ≤ ε * v + ε * u + ε ^ 2 := by
  have he := (norm_nonneg _).trans ha'
  rw [show a' * b' - a * b = ((a' - a) * b + (b' - b) * a) +
      (a' - a) * (b' - b) by ring, sq]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul]
    exact mul_le_mul ha' hb (norm_nonneg _) he
  · rw [norm_mul]
    exact mul_le_mul hb' ha (norm_nonneg _) he
  · rw [norm_mul]
    exact mul_le_mul ha' hb' (norm_nonneg _) he

/-- The normalization cancels the number of frequencies. -/
theorem average_error {A B A' B' : ℕ → ℂ} {u v ε : ℝ} (hm : 0 < m)
    (ha : ∀ h < m, ‖A h‖ ≤ u) (hb : ∀ h < m, ‖B h‖ ≤ v)
    (ha' : ∀ h < m, ‖A' h - A h‖ ≤ ε) (hb' : ∀ h < m, ‖B' h - B h‖ ≤ ε) :
    ‖average m A' B' - average m A B‖ ≤ ε * v + ε * u + ε ^ 2 := by
  unfold average
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < m)).mpr
  calc
    _ ≤ ∑ _h ∈ range m, (ε * v + ε * u + ε ^ 2) := by
      refine norm_sum_le_of_le _ fun h hh => ?_
      have hlt := mem_range.mp hh
      exact product_error (ha h hlt) (hb h hlt) (ha' h hlt) (hb' h hlt)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- The precision in bits used for each of the two input sums. -/
def precision (ℓ L D : ℕ) : ℕ :=
  10 + 2 * Nat.clog 2 ℓ + D * Nat.clog 2 (2 * L)

def tolerance (ℓ L D : ℕ) : ℝ := 1 / 2 ^ precision ℓ L D

private theorem dyadic_bound (x n : ℕ) :
    (x : ℝ) ^ n ≤ 2 ^ (n * Nat.clog 2 x) := by
  rw [Nat.mul_comm, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) x

/-- Guard bits for the first bracket. Approximating each root of unity
before exact multiplication by its integer weight is sufficient. -/
theorem weight_error {h n : ℕ} {w : ℕ → ℂ} (hℓ : m ≤ ℓ)
    (hf : ∀ j < m, |f j| ≤ (ℓ : ℤ))
    (hw : ∀ j < m, ‖w j - ((ζ ^ j)⁻¹) ^ h‖ ≤ 1 / 2 ^ (n + 2 * Nat.clog 2 ℓ + 4)) :
    ‖(∑ j ∈ range m, (f j : ℂ) * w j) - weight m ζ f h‖ ≤ 1 / 2 ^ n := by
  let ε : ℝ := 1 / 2 ^ (n + 2 * Nat.clog 2 ℓ + 4)
  have he : 0 ≤ ε := by unfold ε; positivity
  rw [weight, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _j ∈ range m, (ℓ : ℝ) * ε := by
      refine norm_sum_le_of_le _ fun j hj => ?_
      rw [← mul_sub, norm_mul, Complex.norm_intCast]
      have hlt := mem_range.mp hj
      exact mul_le_mul (by exact_mod_cast hf j hlt) (hw j hlt) (norm_nonneg _) (by positivity)
    _ = (m : ℝ) * ℓ * ε := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]
    _ ≤ 2 ^ (2 * Nat.clog 2 ℓ) * ε := by
      apply mul_le_mul_of_nonneg_right _ he
      apply le_trans _ (dyadic_bound ℓ 2)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ) (by positivity)
    _ ≤ 1 / 2 ^ n := by
      unfold ε
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul, pow_add, pow_add, mul_comm _ ((2 : ℝ) ^ n)]
      exact le_mul_of_one_le_right (by positivity) (by norm_num)

/-- A box cardinality bound is the only information needed about its shape. -/
theorem precision_bound {c : ℕ} (hcard : c ≤ (2 * L) ^ D) (ℓ : ℕ) :
    tolerance ℓ L D * c + tolerance ℓ L D * (ℓ : ℝ) ^ 2 +
      tolerance ℓ L D ^ 2 < 1 / 2 := by
  let u : ℝ := 2 ^ (2 * Nat.clog 2 ℓ)
  let v : ℝ := 2 ^ (D * Nat.clog 2 (2 * L))
  have hu : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hv : 1 ≤ v := one_le_pow₀ (by norm_num)
  have hden : 2 ^ precision ℓ L D = (1024 : ℝ) * (u * v) := by
    unfold precision u v
    rw [pow_add, pow_add, mul_assoc]
    norm_num
  have hsmall (x : ℝ) (hx : x ≤ u * v) : tolerance ℓ L D * x ≤ 1 / 1024 := by
    unfold tolerance
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num), hden]
    linarith
  have hcu : (c : ℝ) ≤ v := (show (c : ℝ) ≤ ((2 * L : ℕ) : ℝ) ^ D by
    exact_mod_cast hcard).trans (dyadic_bound _ _)
  have hc := hsmall c (hcu.trans (le_mul_of_one_le_left (by linarith) hu))
  have h2 := hsmall ((ℓ : ℝ) ^ 2)
    ((dyadic_bound ℓ 2).trans (le_mul_of_one_le_right (by linarith : 0 ≤ u) hv))
  have he := hsmall 1 (one_le_mul_of_one_le_of_one_le hu hv)
  rw [mul_one] at he
  have he0 : 0 ≤ tolerance ℓ L D := by
    unfold tolerance
    positivity
  have hsq : tolerance ℓ L D ^ 2 ≤ tolerance ℓ L D := by
    rw [sq]
    exact mul_le_of_le_one_right he0 (by linarith)
  linarith

/-- The real part of the approximate average has a unique integer within
strict distance one half, and rounding returns that integer. -/
theorem unique_round {z : ℂ} {k : ℤ} (h : ‖z - (k : ℂ)‖ < 1 / 2) :
    |z.re - (k : ℝ)| < 1 / 2 ∧ round z.re = k ∧
      ∀ r : ℤ, |z.re - (r : ℝ)| < 1 / 2 → r = k := by
  have hround (r : ℤ) (hr : |z.re - (r : ℝ)| < 1 / 2) : round z.re = r := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hr
    exact round_eq_iff.mpr ⟨by linarith, by linarith⟩
  have hk := (Complex.abs_re_le_norm _).trans_lt h
  rw [Complex.sub_re, Complex.intCast_re] at hk
  exact ⟨hk, hround k hk, fun r hr => (hround r hr).symm.trans (hround k hk)⟩

/-- Reconstruction with the stated precision, for arbitrary approximations
to the two brackets and for an arbitrary finite domain of admissible size. -/
theorem recover {A B : ℕ → ℂ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m)
    (hℓ : m ≤ ℓ) (hf : ∀ j < m, |f j| ≤ (ℓ : ℤ))
    (hs : s.card ≤ (2 * L) ^ D)
    (ha : ∀ h < m, ‖A h - weight m ζ f h‖ ≤ tolerance ℓ L D)
    (hb : ∀ h < m, ‖B h - phase ζ s P h‖ ≤ tolerance ℓ L D) :
    round (average m A B).re = ∑ x ∈ s, f (residue m (P x)) := by
  have hw (h : ℕ) (_ : h < m) := norm_weight hm hζ hℓ hf h
  have hp (h : ℕ) (_ : h < m) := norm_phase hm hζ s P h
  have he := (average_error hm hw hp ha hb).trans_lt (precision_bound hs ℓ)
  rw [scalar_identity hm hζ] at he
  exact (unique_round he).2.1

/-- After integer recovery, reduction in the auxiliary field recovers
the original product sum. The representation of each base is supplied. -/
theorem reduction {K τ : Type*} [Field K] {g : K} (hm : 0 < m)
    (hg : IsPrimitiveRoot g m) (hf : ∀ j < m, (f j : K) = g ^ j)
    (s : Finset ι) (t : Finset τ) (b : τ → K) (α : τ → ℕ) (p : τ → ι → ℤ)
    (hb : ∀ a ∈ t, b a = g ^ α a)
    (hP : ∀ x ∈ s, P x = ∑ a ∈ t, (α a : ℤ) * p a x) :
    ((∑ x ∈ s, f (residue m (P x)) : ℤ) : K) =
      ∑ x ∈ s, ∏ a ∈ t, b a ^ (p a x) := by
  classical
  rw [Int.cast_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [hf _ (residue_lt hm _), pow_residue hm hg, hP x hx]
  clear hP
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [sum_insert hat, prod_insert hat, zpow_add₀ (hg.ne_zero hm.ne'),
      zpow_mul, zpow_natCast, hb a (mem_insert_self _ _),
      ih fun c hc => hb c (mem_insert_of_mem hc)]

section FiniteField

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {i j : ℕ}

private theorem dvd_shift (hi : i < m) (hj : j < m) :
    m ∣ m - i + j ↔ i = j := by
  constructor
  · rintro ⟨a, ha⟩
    have ha' : a < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left m h
      omega
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> simp at ha <;> omega
  · rintro rfl
    rw [Nat.sub_add_cancel hi.le]

/-- The number of nonzero elements is nonzero in the field. -/
theorem cast_period (K : Type*) [Field K] [Fintype K] :
    ((Fintype.card K - 1 : ℕ) : K) = -1 := by
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one, FiniteField.cast_card_eq_zero, zero_sub]

/-- Character orthogonality over all nonzero elements of a finite field. -/
theorem character_sum (hi : i < Fintype.card K - 1) (hj : j < Fintype.card K - 1) :
    (∑ x : Kˣ, ((x : K) ^ i)⁻¹ * (x : K) ^ j) =
      if i = j then ((Fintype.card K - 1 : ℕ) : K) else 0 := by
  calc
    _ = ∑ x : Kˣ, (x : K) ^ (Fintype.card K - 1 - i + j) := by
      refine sum_congr rfl fun x _ => ?_
      rw [pow_add, pow_sub_of_lt _ hi,
        FiniteField.pow_card_sub_one_eq_one _ x.ne_zero, one_mul]
    _ = _ := by simp only [FiniteField.sum_pow_units, dvd_shift hi hj, cast_period]

/-- Coefficient extraction for an ordinary polynomial before truncation. -/
theorem selector (p : Polynomial K) (hp : p.natDegree < Fintype.card K - 1)
    (hi : i < Fintype.card K - 1) :
    p.coeff i = (∑ x : Kˣ, ((x : K) ^ i)⁻¹ * p.eval (x : K)) /
      ((Fintype.card K - 1 : ℕ) : K) := by
  have hne : ((Fintype.card K - 1 : ℕ) : K) ≠ 0 := by
    rw [cast_period]
    exact neg_ne_zero.mpr one_ne_zero
  apply (eq_div_iff hne).mpr
  simp_rw [Polynomial.eval_eq_sum_range' hp, mul_sum]
  rw [sum_comm]
  simp_rw [mul_left_comm (((_ : Kˣ) : K) ^ i)⁻¹ (p.coeff _), ← mul_sum]
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [character_sum hi hi, if_pos rfl]
  · intro j hj hji
    rw [character_sum hi (mem_range.mp hj), if_neg (Ne.symm hji), mul_zero]

/-- Two successive selectors on an ordinary polynomial in Y with coefficients
in K[X]. Specializing X can only decrease the degree in Y. -/
theorem selector₂ (p : Polynomial (Polynomial K))
    (hY : p.natDegree < Fintype.card K - 1)
    (hX : ∀ k < Fintype.card K - 1, (p.coeff k).natDegree < Fintype.card K - 1)
    (hi : i < Fintype.card K - 1) (hj : j < Fintype.card K - 1) :
    (p.coeff j).coeff i =
      (∑ x : Kˣ, ((x : K) ^ i)⁻¹ *
        ((∑ y : Kˣ, ((y : K) ^ j)⁻¹ *
          p.eval₂ (Polynomial.evalRingHom (x : K)) (y : K)) /
            ((Fintype.card K - 1 : ℕ) : K))) / ((Fintype.card K - 1 : ℕ) : K) := by
  rw [selector (p.coeff j) (hX j hj) hi]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  congr 1
  have hs := selector (p.map (Polynomial.evalRingHom (x : K)))
    (Polynomial.natDegree_map_le.trans_lt hY) hj
  simpa only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_map] using hs

end FiniteField

/-- In a prime field the standard nonnegative representatives supply
both the coefficient bound and the required reduction of each entry. -/
def representatives (g : ZMod ℓ) (j : ℕ) : ℤ := (g ^ j).val

theorem recover_prime {τ : Type*} [Fact ℓ.Prime] {g : ZMod ℓ} {A B : ℕ → ℂ}
    (hζ : IsPrimitiveRoot ζ (ℓ - 1)) (hg : IsPrimitiveRoot g (ℓ - 1))
    (t : Finset τ) (b : τ → ZMod ℓ) (α : τ → ℕ) (p : τ → ι → ℤ)
    (hb : ∀ a ∈ t, b a = g ^ α a)
    (hP : ∀ x ∈ s, P x = ∑ a ∈ t, (α a : ℤ) * p a x)
    (hs : s.card ≤ (2 * L) ^ D)
    (hA : ∀ h < ℓ - 1, ‖A h - weight (ℓ - 1) ζ (representatives g) h‖ ≤ tolerance ℓ L D)
    (hB : ∀ h < ℓ - 1, ‖B h - phase ζ s P h‖ ≤ tolerance ℓ L D) :
    (round (average (ℓ - 1) A B).re : ZMod ℓ) =
      ∑ x ∈ s, ∏ a ∈ t, b a ^ (p a x) := by
  have hm : 0 < ℓ - 1 := Nat.sub_pos_of_lt (Fact.out : ℓ.Prime).one_lt
  have hf (j : ℕ) (_ : j < ℓ - 1) : |representatives g j| ≤ (ℓ : ℤ) := by
    unfold representatives
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (g ^ j).val_lt.le
  rw [recover hm hζ (Nat.sub_le _ _) hf hs hA hB]
  apply reduction hm hg _ s t b α p hb hP
  intro j _
  unfold representatives
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

#print axioms orthogonality
#print axioms residue_lt
#print axioms pow_residue
#print axioms inversion
#print axioms scalar_identity
#print axioms norm_weight
#print axioms norm_phase
#print axioms product_error
#print axioms average_error
#print axioms weight_error
#print axioms precision_bound
#print axioms unique_round
#print axioms recover
#print axioms reduction
#print axioms cast_period
#print axioms character_sum
#print axioms selector
#print axioms selector₂
#print axioms recover_prime

end

end ECIdentity.Fourier
