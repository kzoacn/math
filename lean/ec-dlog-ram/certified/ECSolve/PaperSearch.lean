import ECSolve.PaperRate
import ECSolve.TightDegreeEngine

/-!
# The grouped radix and the two costs in §9

The computed answer uses the existing quartic-precision evaluator. The
phase bounds below are obligations for an implementation of the December
15 summation scheme. Correctness of the value alone supplies no time bound.
-/

namespace ECSolve.PaperRate
open Real Filter ECIdentity.Rate SizeRate TraceCRT.BinaryPT Primary

theorem small_pos {n : ℕ} (hn : 1 < n) : 0 < ceilSqrt n := by
  have h := le_ceilSqrt_sq n
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he] at h
  simp at h
  omega

theorem radix_odd {n d : ℕ} (hn : 1 < n) : Odd (radixY d n) :=
  (Tuned.base_odd (Nat.zero_lt_of_lt hn) (small_pos hn)).pow

theorem capacity {n d : ℕ} (hn : 1 < n) (hd : 0 < d) :
    2^n < radixY d n ^ d := by
  unfold radixY
  rw [← pow_mul]
  exact (Tuned.fits (small_pos hn)).trans_le
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Tuned.covers hd))

def job (D : CurveInput) : Tuned.Job where
  D := D
  d := dimension (bitSpan D.q)
  B := radixY (dimension (bitSpan D.q)) (bitSpan D.q)
  hd := tuning.dim_pos (bitSpan_gt_one _)
  hb := radix_odd (bitSpan_gt_one _)
  cap := (bitSpan_capacity (oddModulus_le D)).trans
    (capacity (bitSpan_gt_one _) (tuning.dim_pos (bitSpan_gt_one _)))

def solve (D : CurveInput) := Tuned.Job.run Tuned.improved (job D)

theorem solve_eq (D : CurveInput) : solve D = Algorithm.run D :=
  Tuned.improved_run_eq (job D)

theorem correct (D : CurveInput) :
    Specification.correctPair D (solve D).1 (solve D).2 := by
  rw [solve_eq]
  exact Algorithm.pair_correct D

/-- The grouped schedule also gives the claimed rate for the existing
candidate pool. Its cardinality counts candidates, not evaluation time. -/
theorem grouped_pool_rate :
    ScaleRate (fun n => TightDegree.poolSize (radixY (dimension n) n) (dimension n))
      (√12) := by
  have g : Growth (fun n => radixY (dimension n) n) dimension (√12)⁻¹ :=
    ⟨by positivity, radix_rate tuning, fun _ => tuning.dim_pos, tuning.dim_over_scale⟩
  refine retag g.tight_pool ?_
  rw [← div_eq_mul_inv, div_eq_iff (by positivity : √(12:ℝ) ≠ 0), ← sq, sq_sqrt (by norm_num)]

theorem eventually_large :
    ∀ᶠ q in atTop, TightDegree.poolSize (radixY (dimension (bitSpan q)) (bitSpan q))
      (dimension (bitSpan q)) < q := by
  filter_upwards [SizeRate.eventually_lt grouped_pool_rate.field zero_lt_one] with q hq
  rw [Real.rpow_one] at hq
  exact_mod_cast hq

/-- Nonuniform work per call and per node is allowed. The cost of
preparing nodes and the per-node fixed work are charged separately. -/
structure Node where
  fixedWork : ℕ
  calls : List ℕ

structure Batch where
  setup : ℕ
  nodes : List Node

structure Trace where
  preliminary : ℕ
  batches : List Batch

def Node.work (u : Node) := u.fixedWork + u.calls.sum
def Batch.work (b : Batch) := b.setup + (b.nodes.map Node.work).sum
def Trace.work (z : Trace) := z.preliminary + (z.batches.map Batch.work).sum

structure Charges (z : Trace) (H Y W : ℕ) : Prop where
  preliminary : z.preliminary ≤ H
  queries : z.batches.length ≤ H
  setup : ∀ b ∈ z.batches, b.setup ≤ H * Y^12
  nodes : ∀ b ∈ z.batches, b.nodes.length ≤ H * Y^2
  fixedWork : ∀ b ∈ z.batches, ∀ u ∈ b.nodes, u.fixedWork ≤ H * Y^10
  calls : ∀ b ∈ z.batches, ∀ u ∈ b.nodes, u.calls.length ≤ H * Y^4
  perCall : ∀ b ∈ z.batches, ∀ u ∈ b.nodes, ∀ c ∈ u.calls, c ≤ H * W

private theorem sum_le {α : Type} (f : α → ℕ) (xs : List α) {m a : ℕ}
    (hl : xs.length ≤ m) (hf : ∀ x ∈ xs, f x ≤ a) : (xs.map f).sum ≤ m*a := by
  refine le_trans (b := xs.length*a) ?_ (Nat.mul_le_mul_right a hl)
  clear hl
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (xs.length*a)]
    exact Nat.add_le_add (hf x (by simp)) (ih (fun y hy => hf y (by simp [hy])))

def total (H Y W : ℕ) :=
  H + H * (H * Y^12 + H * Y^2 * (H * Y^10 + H * Y^4 * (H * W)))

theorem Charges.bound {z : Trace} {H Y W : ℕ} (h : Charges z H Y W) :
    z.work ≤ total H Y W := by
  apply Nat.add_le_add h.preliminary
  apply sum_le _ _ h.queries
  intro b hb
  apply Nat.add_le_add (h.setup b hb)
  apply sum_le _ _ (h.nodes b hb)
  intro u hu
  apply Nat.add_le_add (h.fixedWork b hb u hu)
  simpa using sum_le id _ (h.calls b hb u hu) (h.perCall b hb u hu)

/-- Four factors of H suffice after summing calls, nodes and batches. -/
theorem total_le {H Y W : ℕ} (hh : 1 ≤ H) (hy : 1 ≤ Y) :
    total H Y W ≤ 3 * H^4 * (Y^6 * W + Y^12) := by
  have h₁ : H ≤ H^4 * Y^12 := by
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) H).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hy))
  have h₂ := Nat.mul_le_mul_right (Y^12) (Nat.pow_le_pow_right hh (by decide : 2 ≤ 4))
  have h₃ := Nat.mul_le_mul_right (Y^12) (Nat.pow_le_pow_right hh (by decide : 3 ≤ 4))
  unfold total
  nlinarith [Nat.zero_le (H^4 * Y^6 * W)]

def chargesAt (k r n : ℕ) (z : Trace) :=
  Charges z (overhead k n) (radixY (dimension n) n) (windows r (dimension n) n)

def clock (k r q : ℕ) := 3 * budget dimension (4*k) r (bitSpan q)

theorem rate (k r : ℕ) : Specification.rate (clock k r) (√12) := by
  have h := mul_right (fixed 3) (retag (budget_rate tuning (4*k) r) optimum.value)
  exact ⟨h.field, fun _ hε => h.upper hε⟩

theorem work_le {k r q : ℕ} {z : Trace} (h : chargesAt k r (bitSpan q) z) :
    z.work ≤ clock k r q := by
  refine h.bound.trans ?_
  have hy := (radix_rate tuning).pos _ (bitSpan_gt_one q)
  have hh := (overhead_rate k).pos _ (bitSpan_gt_one q)
  refine (total_le hh hy).trans_eq ?_
  unfold clock budget overhead
  simp only [← pow_mul, Nat.mul_comm k 4, mul_assoc]

/-- A controller must execute the computation within the accounted work.
The trace alone does not witness execution. -/
theorem search_of_charges {s k r : ℕ} (δ : MultiTape.Control (Fin (s+1)))
    (run : ∀ D : CurveInput, ∃ z : Trace, chargesAt k r (bitSpan D.q) z ∧
      MultiTape.Within δ (Specification.input D) (Specification.output (solve D).2) z.work) :
    ∃ time : ℕ → ℕ, Specification.rate time (√12) ∧
      ∀ D : CurveInput, ∃ a, Specification.correct D a ∧
        MultiTape.Within δ (Specification.input D) (Specification.output a) (time D.q) := by
  refine ⟨clock k r, rate k r, fun D => ?_⟩
  obtain ⟨z,hz,hr⟩ := run D
  exact ⟨_,(correct D).2,hr.mono (work_le hz)⟩

end ECSolve.PaperRate
