/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/KannanLoop.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.KannanPair
import DLog.KannanTail

/-!
# The exact Kannan improvement loop

The analysis follows the actual tail projections and compares their
number with the initial ratio. The two basic LLL and Gauss guarantees
are isolated so that the proof does not depend on their implementation.
-/

namespace DLog.ReductionSpec

open Matrix
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.Kannan (Step improve tailStep save)
open DLog.GramShortest (normSq first search)

variable {n : ℕ}

theorem project_valid {G : QMat (n+1)} (hg : Valid G) : Valid (Kannan.project G) := by
  obtain ⟨F, hf, he⟩ := hg
  obtain ⟨U, hu, hp⟩ := Triangular.triangularize hf
  have H : RationalGeometry.castMatrix G = (U * F)ᵀ * (U * F) := by
    rw [he, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hu, Matrix.one_mul]
  exact ⟨_, (HKZ.tailBlock_positive hp).det_pos.ne', ExactReduction.project_gram hp H⟩

theorem ratio_transfer {G : QMat (n+1)} (hg : Valid G) {M N : ZMat (n+1)}
    (hm : IsUnit M) (hn : IsUnit N) (h : change G M 0 0 = change G N 0 0) :
    ratio (change G M) = ratio (change G N) := by
  simp only [ratio, minimumSq_change hg (Nat.succ_pos n) hm,
    minimumSq_change hg (Nat.succ_pos n) hn, h]

theorem initial_log (h : Initial) {G : QMat (n+1)} (hg : Valid G) :
    Real.logb 2 (ratio (change G (RationalLLL.lll G))) ≤ (↑(n+1 : ℕ) : ℝ) / 2 := by
  have hm := RationalLLL.lll_isUnit G
  have hc := h G hg _ (GramShortest.search_spec hg (Nat.succ_pos _)).1
  rw [GramShortest.normSq_first] at hc
  have hr := one_le_ratio (hg.change hm)
  let H := change G (RationalLLL.lll G)
  have hb : (1 : ℝ) < 2 := by norm_num
  have hs : (ratio H)^2 ≤ (2 : ℝ)^(n+1) := by
    have h₀ : 0 < (minimumSq G : ℝ) := by exact_mod_cast minimumSq_pos hg (Nat.succ_pos _)
    have h₁ := GramShortest.normSq_pos (hg.change hm) (GramShortest.first_ne_zero (Nat.succ_pos _))
    rw [GramShortest.normSq_first] at h₁
    have hh : (0 : ℝ) < (H 0 0 : ℝ) := by exact_mod_cast h₁
    have ht : H 0 0 ≤ 2^(n+1) * minimumSq G := hc
    rw [ratio, minimumSq_change hg (Nat.succ_pos _) hm,
      Real.sq_sqrt (div_nonneg hh.le h₀.le), div_le_iff₀ h₀]
    exact_mod_cast ht
  have hp : 0 < ratio H := lt_of_lt_of_le zero_lt_one hr
  have hl := (Real.logb_le_logb hb (pow_pos hp 2) (by positivity)).mpr hs
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one hb] at hl
  change Real.logb 2 (ratio H) ≤ _
  push_cast at hl ⊢
  linarith

/-- A finite record of the two improvements on failed tests. -/
def Failures (x : ℝ) (m : ℕ) : Prop :=
  ∃ a : ℕ → ℝ, a 0 = x ∧ 0 ≤ a m ∧
    (∀ i < m, a (i+1) ≤ (1 + a i) / 2) ∧
    ∀ i < m, a (i+1) ≤ a i - 1/8

theorem Failures.nil {x : ℝ} (hx : 0 ≤ x) : Failures x 0 :=
  ⟨fun _ => x, rfl, hx, by simp, by simp⟩

theorem Failures.prepend {x y : ℝ} {m : ℕ} (h : Failures y m)
    (h₁ : y ≤ (1 + x) / 2) (h₂ : y ≤ x - 1/8) : Failures x (m+1) := by
  obtain ⟨a, ha, hm, hu, hv⟩ := h
  let a' : ℕ → ℝ := fun i => Nat.casesOn i x a
  refine ⟨a', rfl, hm, ?_, ?_⟩
  · rintro (_ | i) hi
    · exact ha.le.trans h₁
    · exact hu i (Nat.lt_of_succ_lt_succ hi)
  · rintro (_ | i) hi
    · exact ha.le.trans h₂
    · exact hv i (Nat.lt_of_succ_lt_succ hi)

theorem Failures.bounds {x : ℝ} {s m : ℕ} (h : Failures x m) (h₀ : x ≤ (s : ℝ)/2) :
    m < 4*s+4 ∧ m < Nat.clog 2 (s+1) + 16 := by
  obtain ⟨a, ha, hm, hu, hv⟩ := h
  have hd := KannanBound.decrease_bound hv 0 m (by omega)
  rw [zero_add, ha] at hd
  have hl : (m : ℝ) ≤ 4 * s := by linarith
  have he : m ≤ 4 * s := by exact_mod_cast hl
  exact ⟨by omega, KannanBound.failure_bound (by rw [ha]; linarith) hm hu hv⟩

/-- The next state on a failed comparison. -/
def shorten (G : QMat (n+3)) (y : Step (n+3)) : Step (n+3) :=
  save (y.matrix * pair (change G y.matrix)) y.finished

theorem shorten_finished (G : QMat (n+3)) (y : Step (n+3)) :
    (shorten G y).finished = y.finished := rfl

theorem shorten_unit (G : QMat (n+3)) {y : Step (n+3)} (hy : IsUnit y.matrix) :
    IsUnit (shorten G y).matrix := by
  rw [shorten, Kannan.save_matrix]
  exact hy.mul (pair_unit _)

/-- Sum of the fees of the lower-rank calls in the exact loop. -/
def loopWork (red : QMat (n+2) → Step (n+2)) (fee : QMat (n+2) → ℕ)
    (G : QMat (n+3)) : ℕ → Step (n+3) → ℕ
  | 0, _ => 0
  | f+1, x =>
    let y := tailStep red G x
    let H := change G y.matrix
    fee (Kannan.project (change G x.matrix)) +
      if 3 * H 0 0 ≤ 4 * H 1 1 then 0 else loopWork red fee G f (shorten G y)

/-- The test succeeded on a size-reduced basis with an HKZ suffix. -/
def Ready (G : QMat (n+3)) (x : Step (n+3)) : Prop :=
  x.finished = true ∧ IsUnit x.matrix ∧ Tail (change G x.matrix) ∧
    3 * change G x.matrix 0 0 ≤ 4 * change G x.matrix 1 1


/-- A bound on all lower-dimensional calls can be charged uniformly
even if the projected Gram matrices change after every failed test. -/
def Allowance (fee : QMat n → ℕ) (B : ℝ) : Prop :=
  ∀ G, Valid G → (fee G : ℝ) ≤ B

theorem loop_analysis (hp : Planar) {red : QMat (n+2) → Step (n+2)} (hr : Correct red)
    {fee : QMat (n+2) → ℕ} {B : ℝ} (hb : 0 ≤ B) (hf : Allowance fee B)
    {G : QMat (n+3)} (hg : Valid G) (f : ℕ) {x : Step (n+3)}
    (hx : IsUnit x.matrix) (hxf : x.finished = true) :
    ∃ m : ℕ, Failures (Real.logb 2 (ratio (change G x.matrix))) m ∧
      (loopWork red fee G f x : ℝ) ≤ ((m : ℝ)+1) * B ∧
      (m = f ∨ Ready G (improve red G f x)) := by
  induction f generalizing x with
  | zero =>
    have hpos := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (one_le_ratio (hg.change hx))
    exact ⟨0, Failures.nil hpos, by simpa [loopWork] using hb, Or.inl rfl⟩
  | succ f ih =>
    let y := tailStep red G x
    let H := change G y.matrix
    have hcost := hf _ (project_valid (hg.change hx))
    obtain ⟨hyf, hy, ht, he⟩ := tailStep_spec hr hg hx hxf
    have hr₀ : ratio H = ratio (change G x.matrix) := ratio_transfer hg hy hx he
    by_cases h : 3 * H 0 0 ≤ 4 * H 1 1
    · have hpos := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        (one_le_ratio (hg.change hx))
      refine ⟨0, Failures.nil hpos, ?_, Or.inr ?_⟩
      · rw [loopWork]; dsimp only; rw [if_pos h, Nat.add_zero]
        simpa only [Nat.cast_zero, zero_add, one_mul] using hcost
      · rw [improve]; (try dsimp only); rw [if_pos h]
        exact ⟨hyf, hy, ht, h⟩
    · let z := shorten G y
      have hz : IsUnit z.matrix := shorten_unit G hy
      have hzf : z.finished = true := (shorten_finished G y).trans hyf
      obtain ⟨m, trace, hfee, hext⟩ := ih hz hzf
      have heq : change G z.matrix = change H (pair H) := by
        rw [show z = shorten G y from rfl, shorten, Kannan.save_matrix, change_mul]
      obtain ⟨h₁, h₂⟩ := pair_contraction hp ht h
      have inc := KannanBound.ratio_step (one_le_ratio (hg.change hy))
        (one_le_ratio ((hg.change hy).change (pair_unit H))) h₁ h₂
      change Real.logb 2 (ratio (change H (pair H))) ≤ (1 + Real.logb 2 (ratio H)) / 2 ∧
        Real.logb 2 (ratio (change H (pair H))) ≤ Real.logb 2 (ratio H) - 1/8 at inc
      rw [← heq, hr₀] at inc
      refine ⟨m+1, trace.prepend inc.1 inc.2, ?_, ?_⟩
      · rw [loopWork]; dsimp only; rw [if_neg h, Nat.cast_add, Nat.cast_succ]
        exact (add_le_add hcost hfee).trans_eq (by ring)
      · rw [improve]; (try dsimp only); rw [if_neg h]
        exact hext.imp (congrArg Nat.succ) id

/-- The polynomial loop limit is never exhausted. In fact the total
number of projected reductions here is only logarithmic in the rank. -/
theorem improve_spec (hi : Initial) (hp : Planar) {red : QMat (n+2) → Step (n+2)}
    (hr : Correct red) {fee : QMat (n+2) → ℕ} {B : ℝ} (hb : 0 ≤ B)
    (hf : Allowance fee B) {G : QMat (n+3)} (hg : Valid G) :
    let x := save (RationalLLL.lll G) true
    let f := 4 * (n+3) + 4
    Ready G (improve red G f x) ∧
      (loopWork red fee G f x : ℝ) ≤ ((Nat.clog 2 (n+4) : ℝ) + 16) * B := by
  let x := save (RationalLLL.lll G) true
  have hx : IsUnit x.matrix := by
    rw [show x = _ from rfl, Kannan.save_matrix]
    exact RationalLLL.lll_isUnit G
  have hh : Real.logb 2 (ratio (change G x.matrix)) ≤ (↑(n+3 : ℕ) : ℝ) / 2 := by
    rw [show x = _ from rfl, Kannan.save_matrix]
    exact initial_log hi hg
  obtain ⟨m, trace, hcost, done⟩ := loop_analysis hp hr hb hf hg (4*(n+3)+4) hx rfl
  obtain ⟨hlt, hlog⟩ := trace.bounds hh
  refine ⟨done.resolve_left hlt.ne, hcost.trans (mul_le_mul_of_nonneg_right ?_ hb)⟩
  exact_mod_cast (show m+1 ≤ Nat.clog 2 (n+4) + 16 from hlog)

end DLog.ReductionSpec
