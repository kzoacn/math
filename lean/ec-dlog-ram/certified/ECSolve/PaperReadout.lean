import ECSolve.PaperNodes
import ECSolve.TraceReadDense

/-!
# Field-operation accounting for geometric readout

As in §8.1 we count a field power as one operation. The callback receives
the index of the sample and pays for evaluating that sample. These counters
do not imply that exponentiation or a sample takes constant bit time.
-/

namespace ECSolve.Geometric
open TraceRead Finset Polynomial
variable {F : Type*} [Field F] (ξ : F)

def numerator (N : ℕ) : ℕ → Run F
  | 0 => ⟨1,1⟩
  | i+1 =>
    let p := numerator N i
    ⟨(ξ^N - ξ^i) * p.val / (1-ξ^(i+1)), p.cost + 12⟩

theorem numerator_spec (N i : ℕ) :
    (numerator ξ N i).val = productCoeff ξ N i ∧ (numerator ξ N i).cost = 1 + 12*i := by
  induction i with
  | zero => simp [numerator, productCoeff]
  | succ i ih =>
    simp only [numerator, productCoeff, ih.1, ih.2]
    exact ⟨trivial, by omega⟩

def denominator : ℕ → Run F
  | 0 => ⟨1,1⟩
  | i+1 =>
    let d := denominator i
    ⟨d.val * term ξ 0 i, d.cost + 8⟩

theorem denominator_spec (N : ℕ) :
    (denominator ξ N).val = denom ξ N 0 ∧ (denominator ξ N).cost = 1 + 8*N := by
  induction N with
  | zero => simp [denominator, denom]
  | succ i ih =>
    simp only [denominator, ih.1, ih.2, denom, prod_range_succ]
    exact ⟨trivial, by omega⟩

def loop (N m : ℕ) (p : F) (f : ℕ → Run F) (j : ℕ) (s : F × F) (acc : F) : ℕ → Run F
  | 0 => ⟨acc,1⟩
  | count+1 =>
    let v := f j
    let a := acc + v.val * (s.1 / s.2)
    if count = 0 then ⟨a, v.cost + 8⟩
    else
      let t := loop N m p f (j+1) (advance ξ N m p j s) a count
      ⟨t.val, v.cost + 40 + t.cost⟩

theorem loop_value (N m : ℕ) (p : F) (f : ℕ → Run F) (j : ℕ)
    (s : F × F) (acc : F) (count : ℕ) :
    (loop ξ N m p f j s acc count).val = stream ξ N m p (fun i => (f i).val) j s acc count := by
  induction count generalizing j s acc with
  | zero => rfl
  | succ c ih =>
    simp only [loop, stream]
    split
    · rfl
    · exact ih _ _ _

theorem loop_cost (N m : ℕ) (p : F) (f : ℕ → Run F) (j : ℕ)
    (s : F × F) (acc : F) (count : ℕ) :
    (loop ξ N m p f j s acc count).cost ≤
      1 + 40*count + ∑ i ∈ range count, (f (j+i)).cost := by
  induction count generalizing j s acc with
  | zero => simp [loop]
  | succ c ih =>
    rw [loop, sum_range_succ', Nat.add_zero]
    split
    · subst c; simp; omega
    · have h := ih (j+1) (advance ξ N m p j s) (acc + (f j).val * (s.1 / s.2))
      have he : (∑ i ∈ range c, (f (j+(i+1))).cost) =
          ∑ i ∈ range c, (f (j+1+i)).cost := by
        apply sum_congr rfl
        intro i _
        rw [show j+(i+1) = j+1+i by omega]
      rw [← he] at h
      simp only [Nat.add_zero]
      omega

def read (N m : ℕ) (f : ℕ → Run F) : Run F :=
  let p := numerator ξ N m
  let d := denominator ξ N
  let z := loop ξ N m p.val f 0 ((ξ^m-ξ^N) * p.val / (1-ξ^N), d.val) 0 N
  ⟨z.val, p.cost + d.cost + z.cost + 12⟩

theorem read_cost {N m : ℕ} (hm : m < N) (f : ℕ → Run F) :
    (read ξ N m f).cost ≤ 60*N + 15 + ∑ i ∈ range N, (f i).cost := by
  have h := loop_cost ξ N m (numerator ξ N m).val f 0
    ((ξ^m-ξ^N) * (numerator ξ N m).val / (1-ξ^N), (denominator ξ N).val) 0 N
  simp only [zero_add] at h
  simp only [read, (numerator_spec ξ N m).2, (denominator_spec ξ N).2]
  omega

theorem read_correct {N m : ℕ} (h : Separated ξ N) (hξ : ξ ≠ 0)
    (hm : m < N) (p : F[X]) (hp : p.degree < N) (f : ℕ → Run F)
    (hf : ∀ i < N, (f i).val = p.eval (node ξ i)) :
    (read ξ N m f).val = p.coeff m := by
  have he : (read ξ N m f).val = coefficient ξ N m (fun i => (f i).val) := by
    simp only [read, loop_value, (numerator_spec ξ N m).1, (denominator_spec ξ N).1,
      coefficient, start]
  rw [he, coefficient_eq h hξ hm]
  have hs := recover h hξ hm p hp
  rw [coefficient_eq h hξ hm] at hs
  refine Eq.trans (congrArg (fun q : F[X] => q.coeff m) ?_) hs
  exact Lagrange.interpolate_eq_of_values_eq_on _ _ fun i hi => hf i (mem_range.mp hi)

end ECSolve.Geometric

namespace ECSolve.PaperRate
open Filter Real ECIdentity.Rate SizeRate TraceCRT.BinaryPT

/-- Maximum axis size Y⁴ times the subleading factor in §8.1. -/
def axis (k n : ℕ) := overhead k n * radixY (dimension n) n ^ 4

theorem axis_rate (k : ℕ) : ScaleRate (axis k) (4 / √12) := by
  refine retag (mul_right (overhead_rate k) ((radix_rate tuning).pow 4)) ?_
  norm_num [div_eq_mul_inv]

theorem axis_room (k : ℕ) :
    ∀ᶠ q in atTop, axis k (bitSpan q)^2 + 2 ≤ q := by
  have h := ((axis_rate k).pow 2).add (fixed 2)
  filter_upwards [SizeRate.eventually_lt h.field zero_lt_one] with q hq
  rw [Real.rpow_one] at hq
  exact_mod_cast hq.le

/-- The axis search tests at most N powers on each of N²+2 candidates. -/
theorem test_count_rate (k : ℕ) :
    ScaleRate (fun n => (axis k n ^ 2 + 2) * axis k n) (√12) := by
  have h := axis_rate k
  refine retag (((h.pow 2).add (fixed 2)).mul h) ?_
  norm_num only [Nat.cast_ofNat]
  rw [max_eq_left (by positivity), ← mul_div_assoc, ← add_div, div_eq_iff (by positivity),
    ← sq, sq_sqrt (by norm_num)]
  norm_num

end ECSolve.PaperRate
