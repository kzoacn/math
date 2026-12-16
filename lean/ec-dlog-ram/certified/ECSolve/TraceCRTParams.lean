import ECSolve.TraceCRTBounds

/-!
# Executable dimension and odd radix

All three parameters are computed by integer arithmetic from q.
Their equalities with the real-ceiling definitions in the analytic
estimates allow use of the proved dimension and radix rates.
-/

namespace ECSolve.TraceCRT.BinaryPT

open Real Filter ECIdentity.Rate

variable {I : Type} {X : I → Tree} {q n r : I → ℕ}

/-- Ceiling division with the natural convention of value zero for
denominator zero. The parameter calculations use positive denominators. -/
def ceilQuot (n r : ℕ) : ℕ := (n + r - 1) / r

theorem ceilQuot_eq (n r : ℕ) : ceilQuot n r = ⌈(n : ℝ) / r⌉₊ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [ceilQuot]
  have h (k : ℕ) : ceilQuot n r ≤ k ↔ ⌈(n : ℝ) / r⌉₊ ≤ k := by
    rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hr), ← Nat.cast_mul,
      Nat.cast_le, ceilQuot, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hr, Nat.succ_mul]
    omega
  exact Nat.le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem ceilQuot_le (n r : ℕ) : ceilQuot n r ≤ n := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [ceilQuot]
  rw [ceilQuot_eq, Nat.ceil_le]
  exact div_le_self (by positivity) (by exact_mod_cast hr)

theorem ceilSqrt_natCeil (x : ℝ) : ceilSqrt ⌈x⌉₊ = ⌈√x⌉₊ := by
  have h (k : ℕ) : ceilSqrt ⌈x⌉₊ ≤ k ↔ ⌈√x⌉₊ ≤ k := by
    rw [ceilSqrt_le_iff, Nat.ceil_le, Nat.ceil_le, Nat.cast_pow, sqrt_le_iff]
    exact (and_iff_right (Nat.cast_nonneg k)).symm
  exact Nat.le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem P.ceilQuot (hn : P X n) (hr : P X r) :
    P X (fun i => ceilQuot (n i) (r i)) :=
  ((hn.nadd hr).nsub (P.const X 1)).ndiv hr

theorem Small.ceilQuot (hn : Small X n) (r : I → ℕ) :
    Small X (fun i => ceilQuot (n i) (r i)) :=
  hn.mono fun _ => ceilQuot_le _ _

def columns (q : ℕ) : ℕ :=
  ceilSqrt (ceilQuot (bitSpan q) (Nat.clog 2 (bitSpan q)))

def digitWidth (q : ℕ) : ℕ := ceilQuot (bitSpan q) (columns q)

def oddRadix (q : ℕ) : ℕ := 2 ^ digitWidth q + 1

theorem columns_eq (q : ℕ) : columns q = dim (bits q) := by
  rw [columns, ceilQuot_eq, ceilSqrt_natCeil]
  rfl

theorem digitWidth_eq (q : ℕ) : digitWidth q = width (bits q) := by
  rw [digitWidth, ceilQuot_eq, columns_eq]
  rfl

theorem oddRadix_eq (q : ℕ) : oddRadix q = radix (bits q) := by
  rw [oddRadix, digitWidth_eq]
  rfl

theorem columns_pos (q : ℕ) : 0 < columns q :=
  (columns_eq q).symm ▸ dim_pos (bits_gt_one q)

theorem columns_le (q : ℕ) : columns q ≤ bitSpan q := by
  rw [columns_eq]
  exact dim_le_self (bits_gt_one q)

theorem digitWidth_pos (q : ℕ) : 0 < digitWidth q := by
  rw [digitWidth_eq]
  exact width_pos (bits_gt_one q)

theorem digitWidth_le (q : ℕ) : digitWidth q ≤ bitSpan q := ceilQuot_le _ _

theorem oddRadix_odd (q : ℕ) : Odd (oddRadix q) := by
  rw [oddRadix_eq]
  exact radix_odd (bits_gt_one q)

theorem oddRadix_three (q : ℕ) : 3 ≤ oddRadix q :=
  Nat.succ_le_succ (Nat.le_self_pow (digitWidth_pos q).ne' 2)

theorem bitSpan_covered (q : ℕ) : bitSpan q ≤ digitWidth q * columns q := by
  rw [digitWidth_eq, columns_eq]
  exact width_covers (bits_gt_one q)

theorem oddRadix_covers (q : ℕ) : 2 ^ bitSpan q < oddRadix q ^ columns q := by
  rw [oddRadix_eq, columns_eq]
  exact radix_covers (bits_gt_one q)

theorem bitSpan_capacity {q m : ℕ} (hm : m ≤ 2 * (q + 1)) :
    m + 1 < 2 ^ bitSpan q := by
  have hq := Nat.le_pow_clog (by decide : 1 < 2) q
  have hp : 0 < 2 ^ Nat.clog 2 q := Nat.pow_pos (by decide)
  rw [bitSpan, pow_add]
  omega

/-- Sufficient space for both endpoints even with the elementary point
count bound. There is no lower threshold on the size of the field. -/
theorem oddRadix_capacity {q m : ℕ} (hm : m ≤ 2 * (q + 1)) :
    m + 1 < oddRadix q ^ columns q :=
  (bitSpan_capacity hm).trans (oddRadix_covers q)

theorem columns_ratio :
    Tendsto (fun q => log ((bitSpan q : ℝ) ^ columns q) / lScale q)
      atTop (nhds 1) := by
  simp only [columns_eq, bitSpan_eq]
  apply log_field_ratio (F := fun n => (n : ℝ) ^ dim n)
  simpa only [logb_pow] using dim_tuning.dim_ratio

theorem oddRadix_ratio :
    Tendsto (fun q => log (oddRadix q) / lScale q) atTop (nhds 1) := by
  simp only [oddRadix_eq]
  exact log_field_ratio (F := fun n => radix n) radix_ratio

theorem P.columns (hq : P X q) : P X (fun i => columns (q i)) :=
  (hq.bitSpan.ceilQuot hq.bitSpan.clog_two).ceilSqrt

theorem P.digitWidth (hq : P X q) : P X (fun i => digitWidth (q i)) :=
  hq.bitSpan.ceilQuot hq.columns

theorem P.oddRadix (hq : P X q) : P X (fun i => oddRadix (q i)) :=
  ((P.const X 2).npow hq.digitWidth (hq.bitSpan_small.mono fun _ => digitWidth_le _)).succ

theorem P.columns_small (hq : P X q) : Small X (fun i => BinaryPT.columns (q i)) :=
  hq.bitSpan_small.mono fun _ => columns_le _

theorem P.digitWidth_small (hq : P X q) : Small X (fun i => BinaryPT.digitWidth (q i)) :=
  hq.bitSpan_small.mono fun _ => digitWidth_le _

theorem Small.columns (X : I → Tree) (q : I → ℕ) :
    Small (BinaryPT.scaled X q) (fun i => columns (q i)) :=
  (Small.scaleBudget X q).mono fun _ => (columns_le _).trans (bitSpan_le_budget _)

theorem Small.oddRadix (X : I → Tree) (q : I → ℕ) :
    Small (BinaryPT.scaled X q) (fun i => oddRadix (q i)) :=
  (ScaleRate.radix.small X q).congr fun _ => (oddRadix_eq _).symm

/-- The base is polynomial in the bit parameter and the exponent is
linear in the number of columns. The two constants can differ. -/
theorem Small.pow_columns (X : I → Tree) (q : I → ℕ) (A B : ℕ)
    {b e : I → ℕ} (hb : ∀ i, b i ≤ bitSpan (q i) ^ A)
    (he : ∀ i, e i ≤ B * BinaryPT.columns (q i)) :
    Small (BinaryPT.scaled X q) (fun i => b i ^ e i) := by
  apply Small.of_rate_budget X q 0 0 (A*B)
  intro i
  have hn := Nat.zero_lt_of_lt (bitSpan_gt_one (q i))
  calc
    _ ≤ (bitSpan (q i) ^ A) ^ (B * BinaryPT.columns (q i)) :=
      (Nat.pow_le_pow_left (hb i) _).trans (Nat.pow_le_pow_right (Nat.pow_pos hn) (he i))
    _ = _ := by
      rw [← pow_mul, ← mul_assoc, columns_eq, bitSpan_eq]
      simp only [budget, zero_mul, pow_zero, one_mul]

theorem Small.poly_pow_columns (X : I → Tree) (q : I → ℕ) (B : ℕ)
    {b e : I → ℕ} (hb : Small (fun i => encode (q i)) b)
    (he : ∀ i, e i ≤ B * BinaryPT.columns (q i)) :
    Small (BinaryPT.scaled X q) (fun i => b i ^ e i) := by
  obtain ⟨A, hA⟩ := hb.bitSpan_pow
  exact Small.pow_columns X q A B hA he

theorem Small.span_pow_columns (X : I → Tree) (q : I → ℕ) (C : ℕ) :
    Small (BinaryPT.scaled X q)
      (fun i => (bitSpan (q i) + C) ^ (C * BinaryPT.columns (q i))) := by
  apply Small.pow_columns X q (C+1) C _ (fun _ => le_rfl)
  intro i
  let n := bitSpan (q i)
  have hn : 2 ≤ n := bitSpan_gt_one _
  have hc : C + 1 ≤ n ^ C :=
    (Nat.lt_two_pow_self (n := C)).trans_le (Nat.pow_le_pow_left hn _)
  rw [pow_succ]
  exact (show n + C ≤ (C+1) * n by nlinarith).trans (Nat.mul_le_mul_right _ hc)

theorem Small.two_pow_columns (X : I → Tree) (q : I → ℕ) (C : ℕ) :
    Small (BinaryPT.scaled X q) (fun i => 2 ^ (C * BinaryPT.columns (q i))) :=
  Small.pow_columns X q 1 C (fun i => by rw [pow_one]; exact bitSpan_gt_one _) (fun _ => le_rfl)

/-- Fixed bit-machine for the parameter choice, starting with q alone. -/
theorem parameters_machine :
    ∃ m : StackVM.Machine, ∃ d : ℕ, ∀ q : ℕ, ∀ s u : StackVM.Word,
      m.Runs (StackVM.io ((encode q).bits ++ s) u)
        (StackVM.io ((encode (bitSpan q, columns q, oddRadix q)).bits ++ s) u)
          ((q.size + 3)^d) := by
  have hq : P (fun q : ℕ => encode q) id := P.of_raw (P.input _)
  exact (hq.bitSpan.pair (hq.columns.pair hq.oddRadix)).bitMachine

#print axioms oddRadix_capacity
#print axioms columns_ratio
#print axioms oddRadix_ratio
#print axioms Small.pow_columns
#print axioms Small.span_pow_columns
#print axioms Small.two_pow_columns
#print axioms parameters_machine

end ECSolve.TraceCRT.BinaryPT
