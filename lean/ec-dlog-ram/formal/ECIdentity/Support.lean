import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log

/-!
# Non-cancellation for weighted sums on a cyclic orbit

Assume only a statement about the support of a weight. Its nonzero values
can be unrelated, and its codomain may have positive characteristic.
We use an additive commutative monoid for that codomain, so the lemmas
also apply to the additive monoid of any field.

The half-open intervals in the first part have length at most the order.
The closed intervals in the second part start at one and may be longer
than the order. Only the first positive multiple can occur there, up to
and including the first nonzero sum in the capped doubling sequence.
-/

namespace ECIdentity.Support

open Finset

variable {G A : Type*} [AddGroup G] [AddCommMonoid A]
variable {P Q : G} {w : ℕ → A} {a b c i j U M : ℕ}

/-- The support condition is the only input needed about the weights. -/
def Detects (P Q : G) (w : ℕ → A) : Prop :=
  ∀ i : ℕ, w i ≠ 0 ↔ i • P = Q

theorem unique_in_interval (hwid : b ≤ a + addOrderOf P)
    (hi : a ≤ i) (hi' : i < b) (hj : a ≤ j) (hj' : j < b)
    (h : i • P = j • P) : i = j := by
  have hs : (i - a) • P = (j - a) • P := by
    apply add_right_cancel (b := a • P)
    rw [← add_nsmul, ← add_nsmul, Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, h]
  have hia : i - a < addOrderOf P := by omega
  have hja : j - a < addOrderOf P := by omega
  have : i - a = j - a := nsmul_injOn_Iio_addOrderOf (x := P) hia hja hs
  omega

/-- A hit contributes its exact weight. No division by the weight is used. -/
theorem interval_sum_at_hit (hw : Detects P Q w)
    (hwid : b ≤ a + addOrderOf P) (hi : a ≤ i) (hi' : i < b)
    (hit : i • P = Q) : (∑ j ∈ Ico a b, w j) = w i := by
  refine sum_eq_single_of_mem i (mem_Ico.mpr ⟨hi, hi'⟩) ?_
  intro j hj hne
  obtain ⟨hjlo, hjhi⟩ := mem_Ico.mp hj
  by_contra hnonzero
  exact hne (unique_in_interval hwid hjlo hjhi hi hi' (((hw j).mp hnonzero).trans hit.symm))

theorem interval_sum_ne_zero_iff (hw : Detects P Q w)
    (hwid : b ≤ a + addOrderOf P) :
    (∑ i ∈ Ico a b, w i) ≠ 0 ↔ ∃ i : ℕ, a ≤ i ∧ i < b ∧ i • P = Q := by
  constructor
  · intro h
    obtain ⟨i, hi, hwi⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨i, (mem_Ico.mp hi).1, (mem_Ico.mp hi).2, (hw i).mp hwi⟩
  · rintro ⟨i, hi, hi', hit⟩
    rw [interval_sum_at_hit hw hwid hi hi' hit]
    exact (hw i).mpr hit

/-- In a partition of an interval with a hit, exactly one sum is nonzero. -/
theorem interval_split (hw : Detects P Q w) (hwid : b ≤ a + addOrderOf P)
    (hac : a ≤ c) (hcb : c ≤ b) (hall : (∑ i ∈ Ico a b, w i) ≠ 0) :
    ((∑ i ∈ Ico a c, w i) ≠ 0 ∧ (∑ i ∈ Ico c b, w i) = 0) ∨
    ((∑ i ∈ Ico a c, w i) = 0 ∧ (∑ i ∈ Ico c b, w i) ≠ 0) := by
  obtain ⟨i, hi, hi', hit⟩ := (interval_sum_ne_zero_iff hw hwid).mp hall
  have left := interval_sum_ne_zero_iff hw (a := a) (b := c) (by omega)
  have right := interval_sum_ne_zero_iff hw (a := c) (b := b) (by omega)
  rcases lt_or_ge i c with h | h
  · left
    refine ⟨left.mpr ⟨i, hi, h, hit⟩, ?_⟩
    by_contra bad
    obtain ⟨j, hj, hj', hjQ⟩ := right.mp bad
    have := unique_in_interval hwid hi hi' (hac.trans hj) hj' (hit.trans hjQ.symm)
    omega
  · right
    refine ⟨?_, right.mpr ⟨i, h, hi', hit⟩⟩
    by_contra bad
    obtain ⟨j, hj, hj', hjQ⟩ := left.mp bad
    have := unique_in_interval hwid hi hi' hj (lt_of_lt_of_le hj' hcb) (hit.trans hjQ.symm)
    omega

theorem prefix_sum_ne_zero_iff (hw : Detects P Q w) (hU : U ≤ addOrderOf P) :
    (∑ i ∈ range U, w i) ≠ 0 ↔ ∃ i : ℕ, i < U ∧ i • P = Q := by
  simpa using interval_sum_ne_zero_iff hw (a := 0) (b := U) (by omega)

/-- On one full period, a zero sum proves absence even beyond that period. -/
theorem full_period_iff (hw : Detects P Q w) (hr : 0 < addOrderOf P) :
    (∑ i ∈ range (addOrderOf P), w i) ≠ 0 ↔ ∃ i : ℕ, i • P = Q := by
  rw [prefix_sum_ne_zero_iff hw le_rfl]
  constructor
  · rintro ⟨i, _, h⟩
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    exact ⟨i % addOrderOf P, Nat.mod_lt _ hr, (mod_addOrderOf_nsmul P i).trans h⟩

/-- This is also the subgroup membership criterion, allowing integer multiples. -/
theorem full_period_subgroup_iff (hw : Detects P Q w) (hr : 0 < addOrderOf P) :
    (∑ i ∈ range (addOrderOf P), w i) ≠ 0 ↔ Q ∈ AddSubgroup.zmultiples P := by
  rw [full_period_iff hw hr]
  exact (addOrderOf_pos_iff.mp hr).mem_multiples_iff_mem_zmultiples (y := Q)

theorem prefix_sum_at_hit (hw : Detects P Q w) (hU : U ≤ addOrderOf P)
    (hi : i < addOrderOf P) (hit : i • P = Q) :
    (∑ j ∈ range U, w j) = if i < U then w i else 0 := by
  split
  · next h =>
      rw [range_eq_Ico]
      exact interval_sum_at_hit hw (by omega) (Nat.zero_le _) h hit
  · next h =>
      by_contra bad
      obtain ⟨j, hj, hjQ⟩ := (prefix_sum_ne_zero_iff hw hU).mp bad
      have : i = j := nsmul_injOn_Iio_addOrderOf (x := P) hi (lt_of_lt_of_le hj hU)
        (hit.trans hjQ.symm)
      omega

/-- Adjacent prefixes identify the unique index, including the index zero. -/
theorem prefix_boundary_iff (hw : Detects P Q w) (hi : i < addOrderOf P) :
    ((∑ j ∈ range i, w j) = 0 ∧ (∑ j ∈ range (i + 1), w j) ≠ 0) ↔ i • P = Q := by
  constructor
  · rintro ⟨hzero, hnonzero⟩
    rw [sum_range_succ, hzero, zero_add] at hnonzero
    exact (hw i).mp hnonzero
  · intro hit
    rw [prefix_sum_at_hit hw hi.le hi hit, if_neg (lt_irrefl _),
      prefix_sum_at_hit hw hi hi hit, if_pos (Nat.lt_succ_self _)]
    exact ⟨rfl, (hw i).mpr hit⟩

/-- A positive multiple of the order strictly below twice the order is the order. -/
theorem first_positive_hit (hi : 1 ≤ i) (hi' : i < 2 * addOrderOf P)
    (hit : i • P = 0) : i = addOrderOf P := by
  have hle := addOrderOf_le_of_nsmul_eq_zero hi hit
  have hd := Nat.dvd_sub (addOrderOf_dvd_of_nsmul_eq_zero hit) (dvd_refl _)
  by_contra hne
  have := Nat.le_of_dvd (show 0 < i - addOrderOf P by omega) hd
  omega

theorem order_sum_at_bound (hw : Detects P 0 w) (hU : U < 2 * addOrderOf P) :
    (∑ i ∈ Icc 1 U, w i) = if addOrderOf P ≤ U then w (addOrderOf P) else 0 := by
  split
  · next h =>
      refine sum_eq_single_of_mem (addOrderOf P) (mem_Icc.mpr ⟨by omega, h⟩) ?_
      intro i hi hne
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
      by_contra bad
      exact hne (first_positive_hit hlo (lt_of_le_of_lt hhi hU) ((hw i).mp bad))
  · next h =>
      apply sum_eq_zero
      intro i hi
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hi
      by_contra bad
      exact h ((addOrderOf_le_of_nsmul_eq_zero hlo ((hw i).mp bad)).trans hhi)

theorem order_sum_ne_zero_iff (hw : Detects P 0 w) (hU : U < 2 * addOrderOf P) :
    (∑ i ∈ Icc 1 U, w i) ≠ 0 ↔ addOrderOf P ≤ U := by
  rw [order_sum_at_bound hw hU]
  have hn := (hw (addOrderOf P)).mpr (addOrderOf_nsmul_eq_zero P)
  split <;> simp_all only [ne_eq, not_false_eq_true, not_true_eq_false, iff_self]

/-- Adjacent positive prefixes identify the exact order below the first possible
second hit. The variable i may be zero. -/
theorem order_boundary_iff (hw : Detects P 0 w) (hi : i + 1 < 2 * addOrderOf P) :
    ((∑ j ∈ Icc 1 i, w j) = 0 ∧ (∑ j ∈ Icc 1 (i + 1), w j) ≠ 0) ↔
      i + 1 = addOrderOf P := by
  have h := order_sum_ne_zero_iff hw (show i < 2 * addOrderOf P by omega)
  have hz : (∑ j ∈ Icc 1 i, w j) = 0 ↔ ¬ addOrderOf P ≤ i := by
    simpa only [ne_eq, not_not] using not_congr h
  rw [order_sum_ne_zero_iff hw hi, hz]
  omega

private theorem pow_clog_two_lt_double {r : ℕ} (hr : 0 < r) : 2 ^ Nat.clog 2 r < 2 * r := by
  cases h : Nat.clog 2 r with
  | zero => simp only [pow_zero]; omega
  | succ k =>
    have hk := Nat.pow_lt_of_lt_clog (show k < Nat.clog 2 r by omega)
    rw [pow_succ]
    omega

/-- For a known positive annihilator M, the first nonzero capped sum occurs at
step ⌈log₂(order)⌉. Every smaller bound, including all bisection probes up to
that first upper endpoint, gives the exact comparison with the order. -/
theorem first_doubling (hw : Detects P 0 w) (hM : 0 < M) (hkill : M • P = 0) :
    let k := Nat.clog 2 (addOrderOf P)
    let V := min (2 ^ k) M
    k ≤ Nat.clog 2 M ∧
    (∀ j < k, (∑ i ∈ Icc 1 (min (2 ^ j) M), w i) = 0) ∧
    (addOrderOf P ≤ V ∧ V < 2 * addOrderOf P) ∧
    (∑ i ∈ Icc 1 V, w i) = w (addOrderOf P) ∧
    w (addOrderOf P) ≠ 0 ∧
    ∀ U ≤ V, (∑ i ∈ Icc 1 U, w i) ≠ 0 ↔ addOrderOf P ≤ U := by
  have hr : 0 < addOrderOf P :=
    addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨M, hM, hkill⟩)
  have hle := addOrderOf_le_of_nsmul_eq_zero hM hkill
  have hlow := le_min (Nat.le_pow_clog (show 1 < (2 : ℕ) by decide) (addOrderOf P)) hle
  have hhigh := lt_of_le_of_lt (min_le_left _ M) (pow_clog_two_lt_double hr)
  refine ⟨Nat.clog_mono_right 2 hle, ?_, ⟨hlow, hhigh⟩, ?_, ?_, ?_⟩
  · intro j hj
    have hlt := lt_of_le_of_lt (min_le_left _ M) (Nat.pow_lt_of_lt_clog hj)
    rw [order_sum_at_bound hw (by omega), if_neg (not_le.mpr hlt)]
  · rw [order_sum_at_bound hw hhigh, if_pos hlow]
  · exact (hw _).mpr (addOrderOf_nsmul_eq_zero P)
  · intro U hUV
    exact order_sum_ne_zero_iff hw (lt_of_le_of_lt hUV hhigh)

#print axioms unique_in_interval
#print axioms interval_sum_at_hit
#print axioms interval_sum_ne_zero_iff
#print axioms interval_split
#print axioms prefix_sum_ne_zero_iff
#print axioms full_period_iff
#print axioms full_period_subgroup_iff
#print axioms prefix_sum_at_hit
#print axioms prefix_boundary_iff
#print axioms first_positive_hit
#print axioms order_sum_at_bound
#print axioms order_sum_ne_zero_iff
#print axioms order_boundary_iff
#print axioms first_doubling

end ECIdentity.Support
