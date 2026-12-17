import ECSolve.Frame
import ECSolve.Height
import Mathlib.Data.Nat.Log

/-!
# Halving a lattice index with a usable polar divisor

Each off-anchor coordinate of the difference is the parity of the
requested coordinate. At the anchor we have two choices separated by
two units. The constant margin in the anchor bound keeps both
neighbors of each half in the next smaller box.
-/

namespace ECSolve.QuotientHalve

open ECIdentity.Uniqueness

variable {ι : Type*} {o : ι} {H : ℕ}

abbrev Short (o : ι) (v : ι → ℤ) : Prop :=
  (∀ i, i ≠ o → (v i).natAbs ≤ 1) ∧ (v o).natAbs ≤ 6

def Box (o : ι) (H : ℕ) (v : ι → ℤ) : Prop :=
  (∀ i, i ≠ o → (v i).natAbs ≤ H) ∧ (v o).natAbs ≤ H + 5

/-- A stricter anchor bound leaves room for both adjacent entries. -/
def Inner (o : ι) (H : ℕ) (v : ι → ℤ) : Prop :=
  (∀ i, i ≠ o → (v i).natAbs ≤ H) ∧ (v o).natAbs ≤ H + 4

theorem split_bounds {p q : ι → ℤ} (hv : Box o (2 * H) (p+q))
    (hd : ∀ i, i ≠ o → ((p-q) i).natAbs ≤ 1) (ha : ((p-q) o).natAbs ≤ 3) :
    Inner o H p ∧ Inner o H q := by
  have hoff (i : ι) (hi : i ≠ o) : (p i).natAbs ≤ H ∧ (q i).natAbs ≤ H := by
    have hs := hv.1 i hi
    have ht := hd i hi
    simp only [Pi.add_apply,Pi.sub_apply] at hs ht
    omega
  have h₀ := hv.2
  simp only [Pi.add_apply,Pi.sub_apply] at h₀ ha
  exact ⟨⟨fun i hi => (hoff i hi).1,by omega⟩,⟨fun i hi => (hoff i hi).2,by omega⟩⟩

variable [DecidableEq ι]

theorem Inner.neighbors {p : ι → ℤ} (hp : Inner o H p) :
    Box o H p ∧ Box o H (p + axis o) ∧ Box o H (p - axis o) := by
  obtain ⟨hs,ha⟩ := hp
  refine ⟨⟨hs,by omega⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i hi
    simpa [axis,hi] using hs i hi
  · simp [axis]
    omega
  · intro i hi
    simpa [axis,hi] using hs i hi
  · simp [axis]
    omega

/-- The choice of the difference can depend on any predicate, in
particular nonvanishing after evaluation at the destination. -/
theorem split {v : ι → ℤ} (hv : Box o (2 * H) v) (P : (ι → ℤ) → Prop)
    (hn : P (bits v) ∨ P (bits v + 2 • axis o)) :
    ∃ p q, v = p+q ∧ Short o (p-q) ∧ P (p-q) ∧ Inner o H p ∧ Inner o H q := by
  obtain ⟨s,hs,hp⟩ : ∃ s, (s = 0 ∨ s = axis o) ∧ P (bits v + 2 • s) := by
    rcases hn with hn|hn
    · exact ⟨0,Or.inl rfl,by simpa using hn⟩
    exact ⟨axis o,Or.inr rfl,hn⟩
  let u := fun i => v i / 2
  let p := bits v + u + s
  let q := u - s
  have hv' : v = p+q := by
    calc
      v = bits v + 2 • u := split_bits v
      _ = p+q := by unfold p q; abel
  have hd : p-q = bits v + 2 • s := by unfold p q; abel
  have hoff (i : ι) (hi : i ≠ o) : ((p-q) i).natAbs ≤ 1 := by
    rw [hd]
    rcases hs with rfl|rfl <;> simp [axis,hi,bits] <;> omega
  have ha : ((p-q) o).natAbs ≤ 3 := by
    rw [hd]
    rcases hs with rfl|rfl <;> simp [axis,bits] <;> omega
  exact ⟨p,q,hv',⟨hoff,ha.trans (by decide)⟩,hd.symm ▸ hp,
    split_bounds (hv' ▸ hv) hoff ha⟩

/-- Four entries from the previous level occur in each polar summand.
One more copy of the common denominator absorbs the divisor. -/
def exponent : ℕ → ℕ
  | 0 => 1
  | n+1 => 4 * exponent n + 1

theorem exponent_eq (n : ℕ) : 3 * exponent n + 1 = 4 * (2^n)^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exponent,pow_succ 2 n,mul_pow]
    omega

theorem exponent_bound (hH : 1 ≤ H) :
    3 * exponent (Nat.clog 2 H) + 1 ≤ 16 * H^2 := by
  have hp : 2 ^ Nat.clog 2 H ≤ 2 * H := by
    have h : Nat.clog 2 H ≤ Nat.log 2 H + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) H).le
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega : H ≠ 0))
  rw [exponent_eq]
  apply (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hp 2)).trans
  rw [mul_pow]
  omega

end ECSolve.QuotientHalve
