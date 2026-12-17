/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/Segment.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import DLog.Enumeration
import DLog.Triangular

/-!
# Contiguous block estimates from projected shortest vectors

In QR coordinates the lattice basis is a real upper triangular matrix with
positive diagonal. Apply Minkowski's theorem to an open coordinate cube in a
leading block of each projected suffix.
-/

noncomputable section

namespace DLog.Segment

open DLog.Triangular DLog.Enumeration
open Matrix Module MeasureTheory Metric

variable {n m : ℕ}

/-- The list of Gram–Schmidt lengths in QR order. -/
def lengths (A : Mat n) : List ℝ := List.ofFn fun i => A i i

theorem lengths_prod {A : Mat n} (ha : Positive A) : (lengths A).prod = A.det := by
  rw [lengths, List.prod_ofFn, det_of_upperTriangular ha.upper]

/-- The sup-norm ball on functions is the open cube. Its volume threshold for
Minkowski's theorem is exactly `r ^ n > det A`. -/
theorem cube_point {A : Mat n} (ha : Positive A) {r : ℝ} (hr : 0 < r)
    (hvol : A.det < r ^ n) :
    ∃ z : Z n, z ≠ 0 ∧ ∀ i, |point A z i| < r := by
  classical
  let b := basisOfPiSpaceOfLinearIndependent
    (linearIndependent_cols_of_det_ne_zero ha.det_pos.ne')
  have hb : ⇑b = A.col := coe_basisOfPiSpaceOfLinearIndependent _
  have hcube : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (V n) <
      volume (ball (0 : V n) r) := by
    rw [ZSpan.volume_fundamentalDomain, hb, Real.volume_pi_ball _ hr,
      finrank_fintype_fun_eq_card, Fintype.card_fin]
    change ENNReal.ofReal |Aᵀ.det| * 2 ^ n < ENNReal.ofReal ((2 * r) ^ n)
    rw [det_transpose, abs_of_pos ha.det_pos]
    have he : ENNReal.ofReal (A.det * 2 ^ n) = ENNReal.ofReal A.det * 2 ^ n := by
      rw [ENNReal.ofReal_mul ha.det_pos.le, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [← he, ENNReal.ofReal_lt_ofReal_iff (by positivity), mul_pow, mul_comm A.det]
    exact mul_lt_mul_of_pos_left hvol (by positivity)
  have hsymm (x : V n) (hx : x ∈ ball (0 : V n) r) : -x ∈ ball (0 : V n) r := by
    simpa only [mem_ball_zero_iff, norm_neg] using hx
  let : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨x, hne, hx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hsymm (convex_ball _ _) hcube
  choose z hz using (b.mem_span_iff_repr_mem ℤ (x : V n)).mp x.property
  have he : point A z = (x : V n) := by
    refine Eq.trans ?_ (b.sum_repr _)
    funext i
    simp only [point, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [congrFun hb j, col_apply, mul_comm]
    exact congrArg (fun t => t * A i j) (hz j)
  refine ⟨z, ?_, ?_⟩
  · intro hz0
    apply hne
    apply Subtype.ext
    change (x : V n) = 0
    rw [← he, hz0]
    funext i
    simp [point, mulVec, dotProduct]
  · rw [he]
    simpa only [mem_ball_zero_iff, pi_norm_lt_iff hr, Real.norm_eq_abs] using hx

/-- Every nonzero integer vector in these coordinates has Euclidean length at
least `a`, expressed without taking a square root. -/
def MinLength (A : Mat n) (a : ℝ) : Prop :=
  ∀ z : Z n, z ≠ 0 → a ^ 2 ≤ ∑ i, (point A z i) ^ 2

/-- The first Minkowski bound for an upper triangular basis in dimension `n`. -/
theorem MinLength.bound {A : Mat n} {a : ℝ} (hmin : MinLength A a) (ha : Positive A)
    (hn : 0 < n) (hp : 0 < a) :
    a ^ n ≤ (n : ℝ) ^ ((n : ℝ) / 2) * (lengths A).prod := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos_of_pos hn'
  have hexp : (n : ℝ) ^ ((n : ℝ) / 2) = Real.sqrt n ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hn'.le]
    congr 1
    ring
  rw [lengths_prod ha, hexp, mul_comm, ← div_le_iff₀ (pow_pos hs n), ← div_pow]
  by_contra! h
  obtain ⟨z, hz, hc⟩ := cube_point ha (div_pos hp hs) h
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsum : (∑ i, (point A z i) ^ 2) < ∑ _ : Fin n, (a / Real.sqrt n) ^ 2 := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    simpa only [sq_abs] using pow_lt_pow_left₀ (hc i) (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
    Real.sq_sqrt hn'.le, mul_div_cancel₀ _ hn'.ne'] at hsum
  exact (hmin z hz).not_gt hsum

/-- Restrict the minimum-length condition to a leading block by extending the
coefficient vector with zeros. Upper triangularity forces the last coordinates
of the resulting lattice point to vanish. -/
theorem MinLength.leading {A : Mat (n + m)} {a : ℝ}
    (hmin : MinLength A a) (ha : Positive A) : MinLength (front n m A) a := by
  intro z hz
  let w := Fin.append z (0 : Z m)
  have hw : w ≠ 0 := by
    intro h
    apply hz
    funext i
    simpa only [w, Fin.append_left, Pi.zero_apply] using congrFun h (Fin.castAdd m i)
  have hzero (i : Fin m) (j : Fin n) : A (Fin.natAdd n i) (Fin.castAdd m j) = 0 := by
    apply ha.upper
    change j.val < n + i.val
    omega
  have hf (i : Fin n) : point A w (Fin.castAdd m i) = point (front n m A) z i := by
    simp only [point, mulVec, dotProduct, Fin.sum_univ_add, w, Fin.append_left,
      Fin.append_right, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rfl
  have ht (i : Fin m) : point A w (Fin.natAdd n i) = 0 := by
    simp only [point, mulVec, dotProduct, Fin.sum_univ_add, w, Fin.append_right, Pi.zero_apply,
      hzero, Int.cast_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  simpa only [Fin.sum_univ_add, hf, ht, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    add_zero] using hmin w hw

/-- After projecting out the first `k` columns, the first remaining column
attains the minimum nonzero Euclidean length. The index condition is vacuous
for an empty suffix. -/
def ProjectedShortest (A : Mat n) : Prop :=
  ∀ (k d : ℕ) (e : n = k + d) (i : Fin d), i.val = 0 →
    let B := back k d (e ▸ A)
    MinLength B (B i i)

theorem lengths_length (A : Mat n) : (lengths A).length = n := List.length_ofFn

theorem lengths_pos {A : Mat n} (ha : Positive A) : ∀ x ∈ lengths A, 0 < x := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact ha.diag i

theorem lengths_split (A : Mat (n + m)) :
    lengths A = lengths (front n m A) ++ lengths (back n m A) := by
  rw [lengths, List.ofFn_add]
  rfl

/-- The contiguous inequalities needed by the enumeration argument follow from
the usual HKZ shortest-vector property in the projected suffixes. -/
theorem segment_bound {A : Mat n} (ha : Positive A) (hk : ProjectedShortest A) :
    SegmentBound (lengths A) := by
  intro left a b right he
  have hn : n = left.length + (b.length + 1 + right.length) := by
    have := congrArg List.length he
    simp only [lengths_length, List.length_append, List.length_cons] at this
    omega
  subst n
  let B := back left.length (b.length + 1 + right.length) A
  let C := front (b.length + 1) right.length B
  have hB : Positive B := ha.back_pos
  have hC : Positive C := hB.front_pos
  have htail : lengths B = (a :: b) ++ right :=
    List.append_inj_right ((lengths_split A).symm.trans he) (lengths_length _)
  have hblock : lengths C = a :: b :=
    List.append_inj_left ((lengths_split B).symm.trans htail) (lengths_length _)
  have hhead : C 0 0 = a := by
    rw [lengths, List.ofFn_succ] at hblock
    exact (List.cons.inj hblock).1
  have hm : MinLength B (C 0 0) :=
    hk _ _ rfl (Fin.castAdd right.length (0 : Fin (b.length + 1))) rfl
  have hb := (hm.leading hB).bound hC (Nat.succ_pos _) (hC.diag 0)
  rw [hhead, hblock, List.prod_cons, Nat.cast_add, Nat.cast_one] at hb
  exact hb

end DLog.Segment
