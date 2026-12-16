import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Division-free telescoping and specialization for an unperiodized net

The hypotheses are algebraic ones. In the intended application `R` is a
localized universal integral domain and `σ : R →+* S` is specialization.
The only cancellation of the distinguished net value occurs in `R`.
No condition `σ (W V) ≠ 0` is imposed.

The results below do not construct the geometric net or analyze running time.
-/

namespace ECIdentity.Telescope

open Finset

variable {A R S : Type*} [AddCommGroup A] [CommRing R] [CommRing S]

/-- The vertices left after deleting both endpoints of edge `i`. -/
def rest (n i : ℕ) : Finset ℕ := ((range (n + 1)).erase i).erase (i + 1)

/-- Telescoping after clearing denominators works even at zero vertices. -/
theorem determinant_sum (p q : ℕ → R) (n : ℕ) (hq : q 0 = 0) :
    ∑ i ∈ range n, (q (i + 1) * p i - q i * p (i + 1)) *
      (∏ j ∈ rest n i, p j) = q n * ∏ j ∈ range n, p j := by
  let F (k : ℕ) := q k * ∏ j ∈ (range (n + 1)).erase k, p j
  calc
    _ = ∑ i ∈ range n, (F (i + 1) - F i) := by
      refine sum_congr rfl ?_
      intro i hi
      have h : i < n := mem_range.mp hi
      have hl : i ∈ (range (n+1)).erase (i+1) :=
        mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
      have hr : i+1 ∈ (range (n+1)).erase i :=
        mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
      have L : p i * (∏ j ∈ rest n i, p j) =
          ∏ j ∈ (range (n+1)).erase (i+1), p j := by
        rw [rest, erase_right_comm]
        exact mul_prod_erase _ p hl
      have H : p (i+1) * (∏ j ∈ rest n i, p j) =
          ∏ j ∈ (range (n+1)).erase i, p j := mul_prod_erase _ p hr
      rw [sub_mul, mul_assoc, mul_assoc (q i), L, H]
    _ = F n - F 0 := sum_range_sub F n
    _ = _ := by
      unfold F
      rw [hq, zero_mul, sub_zero, range_add_one, erase_insert notMem_range_self]

/-- Normalization at `e` and the three-term net identity with fourth argument zero. -/
structure NetLaw (W : A → R) (e : A) : Prop where
  zero : W 0 = 0
  odd : ∀ u, W (-u) = -W u
  one : W e = 1
  ward : ∀ u v w,
    W (u + v) * W (u - v) * W w ^ 2 +
    W (v + w) * W (v - w) * W u ^ 2 +
    W (w + u) * W (w - u) * W v ^ 2 = 0

/-- Polarization, with the orientation used in `determinant_sum`. -/
theorem polarized {W : A → R} {e : A} (hw : NetLaw W e) (u v : A) :
    W (u + (e + e)) * W u * W (v + e) ^ 2 -
      W (v + (e + e)) * W v * W (u + e) ^ 2 =
    W (u - v) * W (u + v + (e + e)) := by
  have h := hw.ward (u + e) (v + e) e
  rw [show u + e + (v + e) = u + v + (e + e) by abel,
    show u + e - (v + e) = u - v by abel, hw.one,
    show v + e + e = v + (e + e) by abel, add_sub_cancel_right,
    show e + (u + e) = u + (e + e) by abel,
    show e - (u + e) = -u by abel, hw.odd] at h
  calc
    _ = W (u - v) * W (u + v + (e + e)) -
        (W (u + v + (e + e)) * W (u - v) * (1:R)^2 +
         W (v + (e + e)) * W v * W (u + e)^2 +
         W (u + (e + e)) * (-W u) * W (v + e)^2) := by ring
    _ = _ := by rw [h, sub_zero]

/-- The weighted sum only uses the quotients at the step sizes. -/
def weighted (W : A → R) (e V : A) (a : ℕ → ℕ) (C : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ range n, C (a (i+1) - a i) * W (a (i+1) • V + a i • V + (e+e)) *
    (∏ j ∈ rest n i, W (a j • V + e) ^ 2)

/-- Identify the endpoint quotient in the generic integral domain. -/
theorem regular_identity [IsDomain R] {W : A → R} {e : A} (hw : NetLaw W e)
    {V : A} (hV : W V ≠ 0) {a : ℕ → ℕ} (ha : a 0 = 0)
    (n : ℕ) (hstep : ∀ i < n, a i ≤ a (i+1))
    {C : ℕ → R} (hC : ∀ k : ℕ, W (k • V) = W V * C k) :
    weighted W e V a C n =
      C (a n) * W (a n • V + (e+e)) * ∏ j ∈ range n, W (a j • V + e) ^ 2 := by
  let p (i : ℕ) := W (a i • V + e) ^ 2
  let q (i : ℕ) := W (a i • V + (e + e)) * W (a i • V)
  have hq : q 0 = 0 := by simp [q, ha, hw.zero]
  apply mul_left_cancel₀ hV
  calc
    _ = ∑ i ∈ range n, (q (i+1) * p i - q i * p (i+1)) *
        (∏ j ∈ rest n i, p j) := by
      unfold weighted
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro i hi
      have hd : a (i+1) • V - a i • V = (a (i+1) - a i) • V := by
        apply sub_eq_iff_eq_add.mpr
        rw [← add_nsmul, Nat.sub_add_cancel (hstep i (mem_range.mp hi))]
      unfold p q
      rw [polarized hw, hd, hC]
      ring
    _ = q n * ∏ j ∈ range n, p j := determinant_sum p q n hq
    _ = _ := by
      unfold q p
      rw [hC]
      ring

/-- Specialization needs no cancellation in `S` and no nonvanishing of `σ (W V)`. -/
theorem specialized_identity [IsDomain R] {W : A → R} {e : A} (hw : NetLaw W e)
    {V : A} (hV : W V ≠ 0) {a : ℕ → ℕ} (ha : a 0 = 0)
    (n : ℕ) (hstep : ∀ i < n, a i ≤ a (i+1))
    {C : ℕ → R} (hC : ∀ k : ℕ, W (k • V) = W V * C k) (σ : R →+* S) :
    weighted (σ ∘ W) e V a (σ ∘ C) n =
      σ (C (a n)) * σ (W (a n • V + (e + e))) *
        ∏ j ∈ range n, σ (W (a j • V + e)) ^ 2 := by
  have h := congrArg σ (regular_identity hw hV ha n hstep hC)
  simpa only [weighted, Function.comp_apply, map_sum, map_prod, map_mul, map_pow] using h

/-- Binary homogeneous form, allowing a non-monic leading coefficient. -/
def homogeneous (c : ℕ → R) (d : ℕ) (X Z : R) : R :=
  ∑ j ∈ range (d + 1), c j * X ^ j * Z ^ (d - j)

/-- Only the top coefficient contributes at the divisor `Z = 0`. -/
theorem map_homogeneous_zero (σ : R →+* S) (c : ℕ → R) (d : ℕ)
    (X Z : R) (hz : σ Z = 0) :
    σ (homogeneous c d X Z) = σ (c d) * σ X ^ d := by
  unfold homogeneous
  rw [map_sum, sum_eq_single_of_mem d (mem_range.mpr (Nat.lt_succ_self d))]
  · simp only [map_mul, map_pow, Nat.sub_self, pow_zero, mul_one]
  · intro j hj hne
    have h := mem_range.mp hj
    rw [map_mul, map_pow, hz, zero_pow (by omega : d - j ≠ 0), mul_zero]

variable {G : Type*} [AddCommGroup G]

/--
At an annihilated endpoint the specialized sum detects precisely the zero
of the input group element. In the odd-multiple application `d = (M²−1)/2`
and `c d = M`, where `M = a n`. Only nonvanishing of that leading coefficient
after specialization is needed. The shift is nonzero and not of order two.
-/
theorem support_iff [IsDomain R] [IsDomain S] {W : A → R} {e : A} (hw : NetLaw W e)
    {V : A} (hV : W V ≠ 0) {a : ℕ → ℕ} (ha : a 0 = 0)
    (n : ℕ) (hstep : ∀ i < n, a i ≤ a (i+1))
    {C : ℕ → R} (hC : ∀ k : ℕ, W (k • V) = W V * C k)
    (σ : R →+* S) (π : A →+ G)
    (hzero : ∀ u, σ (W u) = 0 ↔ π u = 0)
    (hkill : a n • π V = 0) (he : π e ≠ 0) (h2e : π e + π e ≠ 0)
    (c : ℕ → R) (d : ℕ) (x : R)
    (hform : C (a n) =
      homogeneous c d (x * W V ^ 2 - W (V + e) * W (V - e)) (W V ^ 2))
    (hlead : σ (c d) ≠ 0) :
    weighted (σ ∘ W) e V a (σ ∘ C) n ≠ 0 ↔ π V = 0 := by
  rw [specialized_identity hw hV ha n hstep hC σ]
  constructor
  · intro h
    by_contra h'
    have hn := (hzero V).not.mpr h'
    have hz : σ (W (a n • V)) = 0 := (hzero _).mpr (by rw [map_nsmul, hkill])
    rw [hC, map_mul] at hz
    have hc : σ (C (a n)) = 0 := (mul_eq_zero.mp hz).resolve_left hn
    exact h (by rw [hc, zero_mul, zero_mul])
  · intro hit
    have hwv : σ (W V) = 0 := (hzero V).mpr hit
    have hwv2 : σ (W V ^ 2) = 0 := by simp [hwv]
    have hp : σ (W (V + e)) ≠ 0 := (hzero _).not.mpr (by simpa [hit] using he)
    have hm : σ (W (V - e)) ≠ 0 := (hzero _).not.mpr (by simpa [hit] using he)
    have hx : σ (x * W V ^ 2 - W (V + e) * W (V - e)) ≠ 0 := by
      rw [map_sub, map_mul, hwv2, mul_zero, zero_sub, map_mul]
      exact neg_ne_zero.mpr (mul_ne_zero hp hm)
    have hc : σ (C (a n)) ≠ 0 := by
      rw [hform, map_homogeneous_zero σ c d _ _ hwv2]
      exact mul_ne_zero hlead (pow_ne_zero _ hx)
    have h2 : σ (W (a n • V + (e + e))) ≠ 0 :=
      (hzero _).not.mpr (by simpa [hit] using h2e)
    refine mul_ne_zero (mul_ne_zero hc h2) (prod_ne_zero_iff.mpr ?_)
    intro j _
    exact pow_ne_zero 2 ((hzero _).not.mpr (by simpa [hit] using he))


/-- The product of small quotients can be formed before specialization.
Only `W V` in the generic domain is cancelled. In particular intermediate
net values in the target may be zero. -/
theorem radix_quotient [IsDomain R] {W : A → R} {V : A} (hV : W V ≠ 0)
    {K : ℕ → A → R} (hK : ∀ b u, W (b • u) = W u * K b u)
    (σ : R →+* S) (c B h : ℕ) :
    σ (K (c * B ^ h) V) =
      σ (K c (B ^ h • V)) * ∏ j ∈ range h, σ (K B (B ^ j • V)) := by
  have chain : ∀ i : ℕ, W (B ^ i • V) =
      W V * ∏ j ∈ range i, K B (B ^ j • V) := by
    intro i
    induction i with
    | zero => simp [one_nsmul]
    | succ i ih => rw [pow_succ', mul_nsmul', hK, ih, prod_range_succ, mul_assoc]
  have eq : K (c * B ^ h) V = K c (B ^ h • V) * ∏ j ∈ range h, K B (B ^ j • V) := by
    apply mul_left_cancel₀ hV
    rw [← hK, mul_nsmul', hK c, chain]
    ring
  rw [eq, map_mul, map_prod]

/-- Every monomial in the homogeneous form has the same total degree. -/
theorem homogeneous_scale (c : ℕ → R) (d : ℕ) (g X Z : R) :
    homogeneous c d (g^2 * X) (g^2 * Z) = g^(2*d) * homogeneous c d X Z := by
  unfold homogeneous
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  have h : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
  calc
    _ = (g ^ 2) ^ j * (g ^ 2) ^ (d - j) * (c j * X ^ j * Z ^ (d - j)) := by
      rw [mul_pow, mul_pow]
      ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le h, ← pow_mul]

/-- Change of index lattice for the regular odd-multiple quotient.
`g` is the quadratic scaling in the change-of-variables formula, normalized
to one on the distinguished basis vector `u`. The equality does not require
`W (T v)` or `U v` to be nonzero, even in the generic ring. -/
theorem pullback_quotient {B : Type*} [AddCommGroup B]
    (W : A → R) (U g : B → R) (T : B →+ A) (u v : B)
    (hT : ∀ z, W (T z) = g z * U z)
    (hquad : g (v + u) * g (v - u) = g v ^ 2)
    (c : ℕ → R) (d : ℕ) (x : R) :
    homogeneous c d (x * W (T v) ^ 2 - W (T v + T u) * W (T v - T u)) (W (T v) ^ 2) =
      g v ^ (2*d) * homogeneous c d (x * U v ^ 2 - U (v+u) * U (v-u)) (U v ^ 2) := by
  rw [← homogeneous_scale, ← map_add, ← map_sub, hT, hT, hT, mul_pow]
  have hm : g (v+u) * U (v+u) * (g (v-u) * U (v-u)) =
      g v ^ 2 * (U (v+u) * U (v-u)) := by
    rw [← hquad]
    ring
  rw [hm, mul_sub, mul_left_comm x]

#print axioms determinant_sum
#print axioms polarized
#print axioms regular_identity
#print axioms specialized_identity
#print axioms map_homogeneous_zero
#print axioms support_iff
#print axioms radix_quotient
#print axioms homogeneous_scale
#print axioms pullback_quotient

end ECIdentity.Telescope
