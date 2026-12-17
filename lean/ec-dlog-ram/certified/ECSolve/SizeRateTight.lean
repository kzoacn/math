import ECSolve.SizeRateTuning
import ECSolve.TightDegree

/-!
# Normalized table lengths with quartic precision

Using the smaller radii at quotient slots lowers the precision rate
from 6/t to 4/t. This changes the rate of the candidate scan from
18/t to 12/t. The final optimization in this file concerns the sum
of the table length and a dimension power. Additional work inside
each scalar query is separate.
-/

namespace ECSolve.SizeRate

open Real Filter ECIdentity.Rate ECSolve.TraceCRT.BinaryPT ECSolve.Expand

variable {B d : ℕ → ℕ} {c t : ℝ}

theorem tight_pool_eq (B d : ℕ) :
    TightDegree.poolSize B d = edgeScan B d (TightDegree.precision B d) :=
  max_eq_left (scan_contains_seeds B d _)

namespace Growth

variable (g : Growth B d c)
include g

theorem tight_coefficient : ScaleRate (fun n => TightDegree.coefficient (d n)) 0 :=
  succ_rate (mul_right (fixed 100) (zero_pow (succ_rate g.dimension le_rfl) 3)) le_rfl

theorem tight_base : ScaleRate (fun n => TightDegree.base (d n)) 0 :=
  mul_right (mul_right (fixed 2) g.short_cap) g.short_count

theorem tight_slotPower : ScaleRate (fun n => TightDegree.slotPower (B n) (d n)) (4*c) :=
  mul_right (mul_right (fixed 8) (zero_pow g.tight_coefficient 2))
    (retag (g.base.pow 4) (by norm_num))

theorem tight_order : ScaleRate (fun n => TightDegree.order (B n) (d n)) (4*c) :=
  mul_right (succ_rate g.tight_base le_rfl)
    (mul_right (mul_right (fixed 5) g.dimension) g.tight_slotPower)

theorem tight_precision : ScaleRate (fun n => TightDegree.precision (B n) (d n)) (4*c) :=
  mul_right (fixed 2) g.tight_order

theorem tight_shift :
    ScaleRate (fun n => edgeShift (B n) (d n) (TightDegree.precision (B n) (d n))) (8*c) := by
  refine retag (g.shift g.tight_precision) ?_
  rw [max_eq_right (by linarith [g.nonneg] : 3*c ≤ 4*c)]
  ring

theorem tight_degree :
    ScaleRate (fun n => edgeDegree (B n) (d n) (TightDegree.precision (B n) (d n))) (8*c) := by
  refine retag (g.degree g.tight_precision) ?_
  rw [max_eq_right (by linarith [g.nonneg] : 3*c ≤ 4*c)]
  ring

theorem tight_nodes :
    ScaleRate (fun n => edgeNodes (B n) (d n) (TightDegree.precision (B n) (d n))) (12*c) := by
  refine retag (g.nodes g.tight_precision (by linarith [g.nonneg])) ?_
  rw [max_eq_right (by linarith [g.nonneg] : 3*c ≤ 4*c)]
  ring

theorem tight_scan :
    ScaleRate (fun n => edgeScan (B n) (d n) (TightDegree.precision (B n) (d n))) (12*c) := by
  refine retag (g.scan g.tight_precision (by linarith [g.nonneg])) ?_
  rw [max_eq_right (by linarith [g.nonneg] : 3*c ≤ 4*c)]
  ring

theorem tight_pool : ScaleRate (fun n => TightDegree.poolSize (B n) (d n)) (12*c) := by
  simp only [tight_pool_eq]
  exact g.tight_scan

theorem tight_side :
    ScaleRate (fun n => 2*TightDegree.precision (B n) (d n) + B n + 2) (4*c) :=
  add_left (add_left (mul_right (fixed 2) g.tight_precision) g.base (by linarith [g.nonneg]))
    (fixed 2) (by linarith [g.nonneg])

end Growth

theorem tight_precision_rate (h : Tuning d t) :
    ScaleRate (fun n => TightDegree.precision (oddBase n (d n)) (d n)) (4/t) :=
  retag (tuned h).tight_precision (div_eq_mul_inv _ _).symm

theorem tight_pool_rate (h : Tuning d t) :
    ScaleRate (fun n => TightDegree.poolSize (oddBase n (d n)) (d n)) (12/t) :=
  retag (tuned h).tight_pool (div_eq_mul_inv _ _).symm

theorem tight_precision_ratio :
    Tendsto (fun q => log (TightDegree.precision (oddRadix q) (columns q)) / lScale q)
      atTop (nhds 4) :=
  field (f := TightDegree.precision) (retag actual.tight_precision (by norm_num))

theorem tight_table_ratio :
    Tendsto (fun q => log (TightDegree.poolSize (oddRadix q) (columns q)) / lScale q)
      atTop (nhds 12) :=
  field (f := TightDegree.poolSize) (retag actual.tight_pool (by norm_num))

theorem tight_tuned_ratio (h : Tuning d t) :
    Tendsto (fun q => log (TightDegree.poolSize (oddBase (bits q) (d (bits q))) (d (bits q))) /
      lScale q) atTop (nhds (12/t)) :=
  (tight_pool_rate h).field

noncomputable def tableEnvelope (pool : ℕ → ℕ → ℕ) (d : ℕ → ℕ) (n : ℕ) :=
  pool (oddBase n (d n)) (d n) + (d n+1)^(d n+1)

theorem envelope_rate (h : Tuning d t) :
    ScaleRate (tableEnvelope Bounds.poolSize d) (max (18/t) (t/2)) :=
  (tuned_pool_rate h).add (dimPower_rate h)

theorem tight_envelope_rate (h : Tuning d t) :
    ScaleRate (tableEnvelope TightDegree.poolSize d) (max (12/t) (t/2)) :=
  (tight_pool_rate h).add (dimPower_rate h)

theorem envelope_balance {a t : ℝ} (ht : 0 < t) (ha : a = t^2/2) :
    Optimal (fun s => max (a/s) (s/2)) t (t/2) := by
  have he : a/t = t/2 := (div_eq_iff ht.ne').mpr (by rw [ha]; ring)
  refine ⟨ht, by rw [he, max_self], ?_⟩
  intro s hs
  rcases le_total s t with hl | hl
  · have hb : t/2 ≤ a/s := (le_div_iff₀ hs).mpr (by rw [ha]; nlinarith)
    exact hb.trans (le_max_left _ _)
  · exact (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 2)).trans (le_max_right _ _)

theorem envelope_optimal : Optimal (fun s => max (18/s) (s/2)) 6 3 := by
  simpa only [show (6:ℝ)/2 = 3 by norm_num] using envelope_balance (by norm_num : (0:ℝ) < 6)
    (by norm_num : (18:ℝ) = 6^2/2)

theorem tight_envelope_optimal : Optimal (fun s => max (12/s) (s/2)) (√24) (√6) := by
  have he : √24 / 2 = √6 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow, sq_sqrt (by norm_num), sq_sqrt (by norm_num)]
    norm_num
  rw [← he]
  exact envelope_balance (by positivity) (by rw [sq_sqrt (by norm_num)]; norm_num)

theorem tunedDim_sqrt24 : Tuning (tunedDim 24 1) √24 := by
  simpa using tunedDim_tuning (by decide : 0 < 24) (by decide : 0 < 1)

theorem envelope_six : ScaleRate (tableEnvelope Bounds.poolSize (tunedDim 36 1)) 3 :=
  retag (envelope_rate tunedDim_six) envelope_optimal.value

theorem tight_envelope_sqrt24 :
    ScaleRate (tableEnvelope TightDegree.poolSize (tunedDim 24 1)) (√6) :=
  retag (tight_envelope_rate tunedDim_sqrt24) tight_envelope_optimal.value

end ECSolve.SizeRate
