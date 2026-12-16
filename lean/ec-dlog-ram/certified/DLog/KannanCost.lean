/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/KannanCost.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.KannanLoop
import DLog.HKZConfirmation
import DLog.Planar
import DLog.LLLRun

/-!
# Work of the recursive rational reduction

Count one unit for each reduction call, and every search node in the
shortest-vector enumeration. The remaining operations of a call, such as
LLL and maintaining the rational Gram matrices, are accounted for by a
polynomial bit-cost factor in the manuscript.
-/

namespace DLog.ReductionSpec

open Matrix
open DLog.RationalGeometry (QMat)
open DLog.GramMatrix (Valid change)
open DLog.Kannan (Step reduce improve save)
open DLog.GramShortest (first search)

variable {n : ℕ}

/-- The extra recursive call made by Kannan.finish when the vector changes. -/
def lastWork (fee : QMat (n+2) → ℕ) (G : QMat (n+3)) (x : Step (n+3)) : ℕ :=
  let H := change G x.matrix
  let z := search H
  if z = first (n+3) then 0 else
    let M := FastMatrix.tabulate (x.matrix * PrimitiveColumn.extend z)
    let L := RationalLLL.lll (change G M)
    fee (Kannan.project (change G (M * L)))

theorem last_le {fee : QMat (n+2) → ℕ} {B : ℝ} (hb : 0 ≤ B) (hf : Allowance fee B)
    {G : QMat (n+3)} (hg : Valid G) {x : Step (n+3)} (hx : IsUnit x.matrix) :
    (lastWork fee G x : ℝ) ≤ B := by
  simp only [lastWork, FastMatrix.tabulate_eq]
  split
  · exact_mod_cast hb
  · apply hf
    apply project_valid
    exact hg.change ((hx.mul (PrimitiveColumn.extend_unit _)).mul (RationalLLL.lll_isUnit _))

theorem Ready.nodes_le {G : QMat (n+3)} {x : Step (n+3)} (h : Ready G x) :
    (QuasiNodes.nodes (change G x.matrix) : ℝ) ≤
      6 ^ (n+3) * Real.sqrt (n+3 : ℕ) ^ (n+3) := by
  obtain ⟨_, _, ⟨R, hr, hg, htail, hsize⟩, ht⟩ := h
  exact (QuasiNodes.nodes_le_of_test hr hg htail hsize ht).trans (QuasiNodes.bound_le _)

/-- Reduce one Gram matrix, including the number of calls in the lower ranks.
The two lower-rank arguments are precisely those passed at tailStep. -/
def cost : (n : ℕ) → QMat n → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | 2, _ => 1
  | n+3, G =>
    let x := save (RationalLLL.lll G) true
    let f := 4*(n+3)+4
    let red := reduce (n+2)
    let fee := cost (n+2)
    let y := improve red G f x
    1 + loopWork red fee G f x + lastWork fee G y + QuasiNodes.nodes (change G y.matrix)

/-- A numerical upper bound independent of the input Gram entries. -/
noncomputable def cap : ℕ → ℝ
  | 0 => 1
  | s+1 => ((Nat.clog 2 (s+2) : ℝ) + 24) * cap s +
    6 ^ (s+1) * Real.sqrt (s+1 : ℕ) ^ (s+1)

theorem cap_ge_one (s : ℕ) : 1 ≤ cap s := by
  induction s with
  | zero => rw [cap]
  | succ s ih =>
    have h : 1 ≤ (Nat.clog 2 (s+2) : ℝ) + 24 := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (s+2))]
    rw [cap]
    exact (one_le_mul_of_one_le_of_one_le h ih).trans (le_add_of_nonneg_right (by positivity))

theorem cap_le (s : ℕ) : cap s ≤ 32 ^ s * Real.sqrt s ^ s := by
  have hr : KannanBound.Recurrence 6 cap := ⟨by rw [cap], fun i => by rw [cap]⟩
  have h := KannanBound.recurrence_bound (by norm_num) hr s
  norm_num at h
  exact h

/-- Composition of the loop proof, the shortest-vector search, and the
optional final call. No hypothesis about the quality of the input basis. -/
theorem induction_step (hi : Initial) (hp : Preserves) (ha : Planar)
    (hr : Correct (reduce (n+2))) (hf : Allowance (cost (n+2)) (cap (n+2))) :
    Correct (reduce (n+3)) ∧ Allowance (cost (n+3)) (cap (n+3)) := by
  have hb := cap_ge_one (n+2)
  have hb₀ := zero_le_one.trans hb
  constructor
  · intro G hg
    obtain ⟨h, _⟩ := improve_spec hi ha hr hb₀ hf hg
    rw [reduce]
    exact finish_spec hp hr hg h.2.1 h.1 h.2.2.1
  · intro G hg
    obtain ⟨h, hloop⟩ := improve_spec hi ha hr hb₀ hf hg
    have hlast := last_le hb₀ hf hg h.2.1
    rw [cost, cap]
    conv_lhs => simp only [Nat.cast_add, Nat.cast_one]
    refine add_le_add ?_ h.nodes_le
    have h₁ := add_le_add (add_le_add hb hloop) hlast
    refine h₁.trans ?_
    change _ ≤ ((Nat.clog 2 (n+4) : ℝ) + 24) * cap (n+2)
    linarith

theorem all_ranks (hi : Initial) (hp : Preserves) :
    ∀ n, Correct (reduce n) ∧ Allowance (cost n) (cap n)
  | 0 => by
    constructor
    · intro G hg
      simp only [reduce, Kannan.save_matrix, change_one]
      exact ⟨rfl, isUnit_one, reduced_zero hg⟩
    · intro G _
      simpa only [cost, Nat.cast_one] using cap_ge_one 0
  | 1 => by
    constructor
    · intro G hg
      simp only [reduce, Kannan.save_matrix, change_one]
      exact ⟨rfl, isUnit_one, reduced_one hg⟩
    · intro G _
      simpa only [cost, Nat.cast_one] using cap_ge_one 1
  | 2 => by
    constructor
    · intro G hg
      simp only [reduce, Kannan.save_matrix]
      exact ⟨rfl, RationalLLL.gauss_isUnit G, RationalLLL.planar G hg⟩
    · intro G _
      simpa only [cost, Nat.cast_one] using cap_ge_one 2
  | n+3 =>
    let H := all_ranks hi hp (n+2)
    induction_step hi hp RationalLLL.planar H.1 H.2


/-- The actual Kannan preparation needs no correction on any legitimate
input, and all flags denoting exhaustion stay clear. -/
theorem reduce_correct (n : ℕ) : Correct (reduce n) :=
  (all_ranks RationalLLL.initial RationalLLL.preserves n).1

theorem cost_le {G : QMat n} (hg : Valid G) :
    (cost n G : ℝ) ≤ 32 ^ n * Real.sqrt n ^ n :=
  ((all_ranks RationalLLL.initial RationalLLL.preserves n).2 G hg).trans (cap_le _)

end DLog.ReductionSpec
