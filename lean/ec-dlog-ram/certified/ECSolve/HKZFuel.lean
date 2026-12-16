import ECSolve.HKZSuffix

/-!
# Computing the exact LLL pass budget

The common denominator is the result of the two nested lcm folds used
by the reduction. Each fold has an additive binary width bound.
The potential is a product of powers of successive pivots. Access to
all pivots follows by computing Schur complements of decreasing rank.
The pass budget is polynomial in rank and input width.
-/

namespace ECSolve.HKZ

open Matrix TraceCRT.BinaryPT
open DLog.RationalGeometry (QMat castMatrix)
open DLog.GramMatrix (Valid)
open DLog.RationalLLL (denominator potential fuel potential_pos potential_integral
  denominator_integral denominator_pos)
open ECSolve.Integral.Program

variable {n : ℕ}

theorem scale_valid {G : QMat n} (hg : Valid G) {d : ℚ} (hd : 0 < d) :
    Valid (d • G) := by
  obtain ⟨F, hF, he⟩ := hg
  have hpos : 0 < (d : ℝ) := Rat.cast_pos.mpr hd
  let c := Real.sqrt (d : ℝ)
  have hc : c * c = (d : ℝ) := Real.mul_self_sqrt hpos.le
  refine ⟨c • F, ?_, ?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.sqrt_pos.mpr hpos).ne') hF
  · rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, ← he]
    ext i j
    exact Rat.cast_mul _ _

private theorem fold_width {A : Type} [Pack A] (f : ℕ → A → ℕ)
    (hf : ∀ a b, (encode (f a b)).width ≤ (encode a).width + (encode b).width)
    (l : List A) (a : ℕ) :
    (encode (l.foldl f a)).width ≤ (encode a).width + (encode l).width := by
  induction l generalizing a with
  | nil => exact Nat.le_add_right _ _
  | cons b l ih =>
    rw [List.foldl_cons, width_encode_cons]
    exact (ih _).trans (by have := hf a b; omega)

private def accumulate (d : ℕ) (q : ℚ) : ℕ := Nat.lcm d q.den

private theorem accumulate_width (d : ℕ) (q : ℚ) :
    (encode (accumulate d q)).width ≤ (encode d).width + (encode q).width := by
  rw [ECSolve.Integral.width_encode_rat, width_encode_nat, width_encode_nat, width_encode_nat]
  have h : (accumulate d q).size ≤ d.size + q.den.size :=
    (size_div_le (d * q.den) (d.gcd q.den)).trans (size_mul_le _ _)
  omega

private def accumulateRow (d : ℕ) (row : Fin n → ℚ) : ℕ := (List.ofFn row).foldl accumulate d

private theorem row_width (d : ℕ) (row : Fin n → ℚ) :
    (encode (accumulateRow d row)).width ≤ (encode d).width + (encode row).width :=
  fold_width _ accumulate_width (List.ofFn row) d

private def rowsList (G : QMat n) := List.ofFn fun i => G i

private theorem denominator_eq (G : QMat n) :
    (rowsList G).foldl accumulateRow 1 = denominator G := by
  simp only [rowsList, accumulateRow, accumulate, List.ofFn_eq_map, List.foldl_map, denominator]

/-- Clearing denominators adds at most the initial accumulator width
to the available bit budget. -/
theorem denominator_width (G : QMat n) :
    (encode (denominator G)).width ≤ 2 + (encode G).width := by
  rw [← denominator_eq]
  exact fold_width _ row_width (rowsList G) 1

theorem potential_eq_suffix (G : QMat n) :
    potential G = ∏ i ∈ Finset.range n, (suffix (i+1) G 0 0)^(i+1) := by
  induction n with
  | zero => simp [potential]
  | succ n ih =>
    rw [potential, DLog.FastMatrix.tabulate_eq, lll_project_eq, ih, Finset.prod_range_succ,
      suffix_self, mul_comm]
    refine congrArg (· * (G 0 0)^(n+1)) (Finset.prod_congr rfl ?_)
    intro i hi
    rw [suffix_lower G (show i+1 ≤ n from Finset.mem_range.mp hi)]

/-- Each projected pivot is bounded by the original diagonal bound.
There are exactly `n*(n+1)/2` factors, counted with multiplicity. -/
theorem Diag.potential_le {G : QMat n} {h : ℕ} (hh : Diag G h) (hg : Valid G) :
    potential G ≤ (2 : ℚ)^(h * (n*(n+1)/2)) := by
  induction n with
  | zero => simp [potential]
  | succ n ih =>
    have hv := DLog.ReductionSpec.project_valid hg
    have he : (n+1) * (n+1+1) / 2 = n+1 + n*(n+1)/2 := by
      rw [show (n+1) * (n+1+1) = n*(n+1) + 2*(n+1) by ring,
        Nat.add_mul_div_left _ _ (by decide), Nat.add_comm]
    rw [potential, DLog.FastMatrix.tabulate_eq, lll_project_eq, he,
      Nat.mul_add, pow_add (2 : ℚ), pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (gram_head_pos hg).le (hh 0) _)
      (ih (hh.project hg) hv) (potential_pos hv).le (by positivity)

theorem denominator_le (G : QMat n) : denominator G ≤ 2^((encode G).width+1) := by
  have hd := denominator_width G
  rw [width_encode_nat] at hd
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- Numeric upper bound on the actual number of permitted passes.
`w` is the width of the original rational Gram matrix. -/
def fuelBound (n w : ℕ) := 3 * ((w+1+w) * (n*(n+1)/2) + 1) + 3

theorem fuel_le {G : QMat n} (hg : Valid G) : fuel G ≤ fuelBound n (encode G).width := by
  let w := (encode G).width
  let A := (denominator G : ℚ) • G
  have hv : Valid A := scale_valid hg (Nat.cast_pos.mpr (denominator_pos _))
  have hh : Diag A (w+1+w) := by
    intro i
    unfold A
    rw [Matrix.smul_apply, smul_eq_mul, pow_add _ (w+1)]
    have hw : (denominator G : ℚ) ≤ 2^(w+1) := by exact_mod_cast denominator_le G
    exact (mul_le_mul_of_nonneg_left ((height_of_width hg).diag i)
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right hw (by positivity))
  obtain ⟨z, hz⟩ := potential_integral hv (denominator_integral G)
  have hp := potential_pos hv
  have ht := hh.potential_le hv
  rw [hz, Int.cast_pos] at hp
  rw [hz] at ht
  have hu : z.natAbs ≤ 2^((w+1+w)*(n*(n+1)/2)) := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs, abs_of_pos hp]
    exact_mod_cast ht
  simp only [fuel, DLog.FastMatrix.tabulate_eq, fuelBound]
  change 3 * ((potential A).num.natAbs.log2 + 1) + 3 ≤ _
  rw [hz, Rat.num_intCast, Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 3
    (Nat.add_le_add_right ((Nat.log_monotone hu).trans (Nat.log_pow (by decide) _).le) 1)) 3

namespace Program

variable {I : Type} {X : I → Tree} {r : I → ℕ} {G : ∀ i, QMat (r i)}

private theorem fold_program {A : I → Type} [∀ i, Pack (A i)] {l : ∀ i, List (A i)} {a : I → ℕ}
    (hl : P X l) (ha : P X a) (f : ∀ i, ℕ → A i → ℕ)
    (hw : ∀ i d b, (encode (f i d b)).width ≤ (encode d).width + (encode b).width)
    (hf : PF₂ X f) : P X (fun i => (l i).foldl (f i) (a i)) := by
  refine hl.foldl ha hf ?_
  obtain ⟨d, hd⟩ := (ha.width.add hl.width).succ
  refine ⟨d, fun i j _ => (fold_width (f i) (hw i) _ _).trans (le_trans ?_ (hd i))⟩
  have hu := width_encode_append ((l i).take j) ((l i).drop j)
  rw [List.take_append_drop] at hu
  dsimp only
  omega

theorem denominator (hG : P X G) :
    P X (fun i => DLog.RationalLLL.denominator (G i)) := by
  have hl : P X (fun i => rowsList (G i)) := hG
  refine (fold_program hl (P.const X 1) (fun _ => accumulateRow) (fun _ => row_width) ?_).congr
    (fun _ => denominator_eq _)
  intro J Y σ _ d row hd hrow
  have hl' : P Y (fun j => List.ofFn (row j)) := hrow
  refine fold_program hl' hd (fun _ => accumulate) (fun _ => accumulate_width) ?_
  intro K Z τ _ e q he hq
  exact he.lcm hq.qden

theorem scale {d : I → ℚ} (hr : P X r) (hs : Small X r) (hd : P X d) (hG : P X G) :
    P X (fun i => d i • G i) := by
  refine fin_matrix hr hs hr hs ?_
  intro J Y σ he u v hu hv
  exact (hd.pull he).qmul (fin_matrix_entries hG he hu hv)

theorem potential (hr : P X r) (hs : Small X r) (hG : P X G) (hv : ∀ i, Valid (G i)) :
    P X (fun i => DLog.RationalLLL.potential (G i)) := by
  simp only [potential_eq_suffix]
  refine hr.qprodRange hs ?_
  intro J Y σ he j hj hp
  have ht := suffix_program (hr.pull he) (hs.pull he) (hG.pull he) (fun t => hv (σ t)) hp.succ hj
  have hz := zero Y j
  exact (fin_matrix_entry ht hz hz).qpow hp.succ ((hs.pull he).mono hj)

theorem fuel (hr : P X r) (hs : Small X r)
    (hG : P X G) (hv : ∀ i, Valid (G i)) :
    P X (fun i => DLog.RationalLLL.fuel (G i)) ∧ Small X (fun i => DLog.RationalLLL.fuel (G i)) := by
  have hc := scale hr hs (denominator hG).qnat hG
  have hp := potential hr hs hc fun i =>
    scale_valid (hv i) (Nat.cast_pos.mpr (DLog.RationalLLL.denominator_pos _))
  have h := hp.qnum.natAbs
  simp only [DLog.RationalLLL.fuel, DLog.FastMatrix.tabulate_eq]
  exact ⟨((P.const X 3).nmul h.log2.succ).nadd (P.const X 3),
    ((Small.const X 3).mul h.small_log2.succ).add (Small.const X 3)⟩

/-- For a packed matrix, the outer list already supplies the rank.
No rank or height bound is needed from the caller. -/
theorem fuel_packed (hG : P X G) (hv : ∀ i, Valid (G i)) :
    P X (fun i => DLog.RationalLLL.fuel (G i)) ∧ Small X (fun i => DLog.RationalLLL.fuel (G i)) := by
  have hm : P X (fun i x y => G i x y) := hG
  obtain ⟨hr, hs⟩ := fin_length hm
  exact fuel hr hs hG hv

end Program
end ECSolve.HKZ
