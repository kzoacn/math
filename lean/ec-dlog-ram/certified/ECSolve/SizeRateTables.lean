import ECSolve.SizeRateFactors

/-!
# Leading constants for scanning and interpolation

For a radix of rate c and precision of rate b, the guard polynomials
have degree of rate b. The sum of the exponents has rate twice the
maximum of 3c and b. The scalar samples and the distinct candidates
therefore have the same normalized logarithm. This computes rates
of table sizes, independently of the cost of each scalar reply.
-/

namespace ECSolve.SizeRate

open Real Filter ECIdentity.Rate ECSolve.TraceCRT.BinaryPT ECSolve.Expand

variable {B d K : ℕ → ℕ} {b c t : ℝ}

theorem poolSize_eq (B d : ℕ) :
    Bounds.poolSize B d = edgeScan B d (Bounds.precision B d) :=
  max_eq_left (scan_contains_seeds B d _)

namespace Growth

variable (g : Growth B d c)
include g

theorem extent_rate (hK : ScaleRate K b) :
    ScaleRate (fun n => extent (B n) (d n) (K n)) (max (3*c) b) := by
  have h : ScaleRate (fun n => B n * edgeH (B n) (d n)) (3*c) :=
    retag (g.base.mul g.height) (by ring)
  exact (add_right (fixed 1) h (by linarith [g.nonneg])).add hK

theorem shift (hK : ScaleRate K b) :
    ScaleRate (fun n => edgeShift (B n) (d n) (K n)) (2 * max (3*c) b) := by
  have hd := add_left (mul_right (fixed 4) g.dimension) g.dimension le_rfl
  refine add_left (mul_right hd (retag ((g.extent_rate hK).pow 2) (by norm_num)))
    g.external ?_
  linarith [le_max_left (3*c) b]

theorem degree (hK : ScaleRate K b) :
    ScaleRate (fun n => edgeDegree (B n) (d n) (K n)) (2 * max (3*c) b) :=
  mul_right (add_left (fixed 2) (mul_right (fixed 3) g.tags) le_rfl) (g.shift hK)

theorem nodes (hK : ScaleRate K b) (hb : 0 ≤ b) :
    ScaleRate (fun n => edgeNodes (B n) (d n) (K n)) (b + 2 * max (3*c) b) :=
  succ_rate ((succ_rate hK hb).mul (g.degree hK)) (by linarith [le_max_right (3*c) b])

theorem scan (hK : ScaleRate K b) (hb : 0 ≤ b) :
    ScaleRate (fun n => edgeScan (B n) (d n) (K n)) (b + 2 * max (3*c) b) :=
  add_left (g.nodes hK hb) (mul_left (succ_rate hK hb) g.slots)
    (by linarith [le_max_right (3*c) b])

theorem shift_at_precision :
    ScaleRate (fun n => edgeShift (B n) (d n) (Bounds.precision (B n) (d n))) (12*c) := by
  refine retag (g.shift g.precision) ?_
  rw [max_eq_right (by linarith [g.nonneg] : 3*c ≤ 6*c)]
  ring

theorem degree_at_precision :
    ScaleRate (fun n => edgeDegree (B n) (d n) (Bounds.precision (B n) (d n))) (12*c) := by
  refine retag (g.degree g.precision) ?_
  rw [max_eq_right (by linarith [g.nonneg] : 3*c ≤ 6*c)]
  ring

theorem nodes_at_precision :
    ScaleRate (fun n => edgeNodes (B n) (d n) (Bounds.precision (B n) (d n))) (18*c) := by
  refine retag (g.nodes g.precision (by linarith [g.nonneg])) ?_
  rw [max_eq_right (by linarith [g.nonneg] : 3*c ≤ 6*c)]
  ring

theorem scan_at_precision :
    ScaleRate (fun n => edgeScan (B n) (d n) (Bounds.precision (B n) (d n))) (18*c) := by
  refine retag (g.scan g.precision (by linarith [g.nonneg])) ?_
  rw [max_eq_right (by linarith [g.nonneg] : 3*c ≤ 6*c)]
  ring

theorem pool : ScaleRate (fun n => Bounds.poolSize (B n) (d n)) (18*c) := by
  simp only [poolSize_eq]
  exact g.scan_at_precision

theorem side : ScaleRate (fun n => 2*Bounds.precision (B n) (d n) + B n + 2) (6*c) :=
  add_left (add_left (mul_right (fixed 2) g.precision) g.base (by linarith [g.nonneg]))
    (fixed 2) (by linarith [g.nonneg])

theorem requests :
    ScaleRate (fun n => 2*(d n)^2*4^(d n)) 0 :=
  mul_right (mul_right (fixed 2) (zero_pow g.dimension 2))
    (g.const_power 4 (by decide) 1 0 (fun _ _ => by omega))

theorem all_nodes :
    ScaleRate (fun n => 2*(d n)^2*2^(5*d n)*
      edgeNodes (B n) (d n) (Bounds.precision (B n) (d n))) (18*c) :=
  mul_right (mul_right (mul_right (fixed 2) (zero_pow g.dimension 2))
    (g.const_power 2 (by decide) 5 0 (fun _ _ => by omega))) g.nodes_at_precision

end Growth

/-- Transfer a two-parameter expression to the rounded executable
radix and dimension over fields of cardinality q. -/
theorem field {f : ℕ → ℕ → ℕ} (h : ScaleRate (fun n => f (radix n) (dim n)) c) :
    Tendsto (fun q => log (f (oddRadix q) (columns q)) / lScale q) atTop (nhds c) := by
  simpa only [oddRadix_eq, columns_eq, bitSpan_eq] using h.field

theorem height_ratio :
    Tendsto (fun q => log (edgeH (oddRadix q) (columns q)) / lScale q) atTop (nhds 2) :=
  field (f := edgeH) (retag actual.height (by norm_num))

theorem netBudget_ratio :
    Tendsto (fun q => log (Degree.netBudget (oddRadix q) (columns q)) / lScale q)
      atTop (nhds 4) :=
  field (f := Degree.netBudget) (retag actual.net (by norm_num))

theorem exponent_ratio :
    Tendsto (fun q => log (Degree.exponent (oddRadix q) (columns q)) / lScale q)
      atTop (nhds 2) :=
  field (f := Degree.exponent) (retag actual.exponent (by norm_num))

theorem order_ratio :
    Tendsto (fun q => log (Degree.order (oddRadix q) (columns q)
      (Degree.netBudget (oddRadix q) (columns q))) / lScale q) atTop (nhds 6) :=
  field (f := fun b d => Degree.order b d (Degree.netBudget b d))
    (retag actual.order (by norm_num))

theorem precision_ratio :
    Tendsto (fun q => log (Bounds.precision (oddRadix q) (columns q)) / lScale q)
      atTop (nhds 6) :=
  field (f := Bounds.precision) (retag actual.precision (by norm_num))

theorem external_ratio :
    Tendsto (fun q => log (edgeExternal (oddRadix q) (columns q)) / lScale q)
      atTop (nhds 6) :=
  field (f := edgeExternal) (retag actual.external (by norm_num))

theorem shift_ratio :
    Tendsto (fun q => log (edgeShift (oddRadix q) (columns q)
      (Bounds.precision (oddRadix q) (columns q))) / lScale q) atTop (nhds 12) :=
  field (f := fun b d => edgeShift b d (Bounds.precision b d))
    (retag actual.shift_at_precision (by norm_num))

theorem edgeDegree_ratio :
    Tendsto (fun q => log (edgeDegree (oddRadix q) (columns q)
      (Bounds.precision (oddRadix q) (columns q))) / lScale q) atTop (nhds 12) :=
  field (f := fun b d => edgeDegree b d (Bounds.precision b d))
    (retag actual.degree_at_precision (by norm_num))

theorem edgeNodes_ratio :
    Tendsto (fun q => log (edgeNodes (oddRadix q) (columns q)
      (Bounds.precision (oddRadix q) (columns q))) / lScale q) atTop (nhds 18) :=
  field (f := fun b d => edgeNodes b d (Bounds.precision b d))
    (retag actual.nodes_at_precision (by norm_num))

theorem edgeScan_ratio :
    Tendsto (fun q => log (edgeScan (oddRadix q) (columns q)
      (Bounds.precision (oddRadix q) (columns q))) / lScale q) atTop (nhds 18) :=
  field (f := fun b d => edgeScan b d (Bounds.precision b d))
    (retag actual.scan_at_precision (by norm_num))

theorem tableSize_rate : ScaleRate (fun n => Bounds.poolSize (radix n) (dim n)) 18 :=
  retag actual.pool (by norm_num)

theorem tableSize_ratio :
    Tendsto (fun q => log (Bounds.tableSize q) / lScale q) atTop (nhds 18) :=
  field (f := Bounds.poolSize) tableSize_rate

theorem tableSize_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, (Bounds.tableSize q : ℝ) ≤ exp ((18 + ε)*lScale q) := by
  simpa only [Bounds.tableSize, oddRadix_eq, columns_eq, bitSpan_eq] using
    tableSize_rate.upper hε

theorem tuned_table_ratio (h : Tuning d t) :
    Tendsto (fun q => log (Bounds.poolSize (oddBase (bits q) (d (bits q))) (d (bits q))) /
      lScale q) atTop (nhds (18/t)) := by
  rw [div_eq_mul_inv (18:ℝ)]
  exact (tuned h).pool.field

end ECSolve.SizeRate
