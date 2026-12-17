/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/LLLRun.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.ReductionBasics
import DLog.LLLTerminal
import DLog.LLLPotential
import DLog.LLLSwap

/-!
# Exact LLL with the implemented swap budget

We fix the common denominator of the input Gram matrix once for the whole
iteration. After any integral unimodular change, the scaled Gram matrix is
still integral and valid. Its potential is at least one. Three exchanges
multiply it by less than one half. The bound below applies to the actual
binary length used by `fuel`, including the terminating sweep.
-/

namespace DLog.RationalLLL

open Matrix
open DLog.Triangular (Z)
open DLog.RationalGeometry (QMat castMatrix)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.GramShortest (normSq first)
open DLog.FastMatrix (tabulate_eq)
open DLog.ReductionSpec (Head change_mul change_one normSq_change)

variable {n : ℕ}

private theorem valid_dilate {G : QMat n} (hg : Valid G) {d : ℚ} (hd : 0 < d) :
    Valid (d • G) := by
  obtain ⟨F, hF, he⟩ := hg
  have hd' : (0 : ℝ) < d := Rat.cast_pos.mpr hd
  refine ⟨Real.sqrt d • F, ?_, ?_⟩
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.sqrt_pos.mpr hd').ne') hF
  · rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hd'.le, ← he]
    ext i j
    simp only [castMatrix, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul]

private theorem change_scale (G : QMat n) (T : ZMat n) (d : ℚ) :
    d • change G T = change (d • G) T := by
  simp only [change, tabulate_eq, Matrix.mul_smul, Matrix.smul_mul]

private theorem integral_change {G : QMat n} (hi : ∀ i j, ∃ a : ℤ, G i j = (a : ℚ))
    (T : ZMat n) (i j : Fin n) :
    ∃ a : ℤ, change G T i j = (a : ℚ) := by
  choose A hA using hi
  let B : ZMat n := Matrix.of A
  have he : G = B.map (Int.castRingHom ℚ) := Matrix.ext hA
  have hkey : change G T = (Tᵀ * B * T).map (Int.castRingHom ℚ) := by
    rw [he]
    simp only [change, tabulate_eq, Matrix.map_mul, Matrix.transpose_map]
  exact ⟨(Tᵀ * B * T) i j, by rw [hkey]; rfl⟩

/-- Three steps suffice per bit, even if the rational is measured by the
absolute numerator without making use of its denominator. -/
theorem geometric_fuel {x : ℚ} (hx : 0 ≤ x) :
    (3 / 4 : ℚ) ^ (3 * (x.num.natAbs.log2 + 1) + 3) * x < 1 := by
  let k := x.num.natAbs.log2 + 1
  have hnum : x ≤ (x.num.natAbs : ℚ) := by
    calc
      x ≤ (x.den : ℚ) * x := le_mul_of_one_le_left hx
        (by exact_mod_cast (show 1 ≤ x.den from x.den_pos))
      _ = (x.num : ℚ) := Rat.den_mul_eq_num _
      _ ≤ _ := by rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
  have hx' : x < (2 : ℚ) ^ k :=
    hnum.trans_lt (by exact_mod_cast (Nat.lt_log2_self (n := x.num.natAbs)))
  have hf : (3 / 4 : ℚ) ^ (3 * k + 3) ≤ (1 / 2 : ℚ) ^ k := by
    refine le_trans (pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 3 / 4)
      (by norm_num) (Nat.le_add_right (3 * k) 3)) ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  calc
    _ ≤ (1 / 2 : ℚ) ^ k * x := mul_le_mul_of_nonneg_right hf hx
    _ < (1 / 2 : ℚ) ^ k * 2 ^ k := mul_lt_mul_of_pos_left hx' (by positivity)
    _ = 1 := by rw [_root_.one_div_pow, one_div_mul_cancel (by positivity)]

private theorem pass_unit (G : QMat n) : IsUnit (readTable (sweep (3/4) G).cols) := by
  rw [isUnit_iff_isUnit_det, sweep_det]
  exact isUnit_one

/-- The running matrix is exactly the change accumulated in the integer table.
A strict descent budget certifies that the zero-fuel fallback cannot be used.
The witness `N` is the accumulated change just before the terminating sweep. -/
theorem iterate_terminal (G : QMat n) (P : ZMat n → ℚ)
    (hlow : ∀ T, IsUnit T → 1 ≤ P T)
    (hdrop : ∀ T, IsUnit T → ∀ i j : Fin n,
      (sweep (3/4) (change G T)).violation = some (i, j) →
      let M := (readTable (sweep (3/4) (change G T)).cols).submatrix id (Equiv.swap i j)
      P (T * M) < 3 / 4 * P T ∧
        normSq (change G (T * M)) (first n) ≤ normSq (change G T) (first n))
    (steps : ℕ) (T : ZMat n) (ht : IsUnit T)
    (hf : (3 / 4 : ℚ) ^ steps * P T < 1) :
    ∃ N : ZMat n, IsUnit N ∧
      (sweep (3/4) (change G N)).violation = none ∧
      readTable (iterate (3/4) steps (change G T) T) =
        N * readTable (sweep (3/4) (change G N)).cols ∧
      normSq (change G N) (first n) ≤ normSq (change G T) (first n) := by
  induction steps generalizing T with
  | zero =>
    rw [pow_zero, one_mul] at hf
    exact ((hlow T ht).not_gt hf).elim
  | succ steps ih =>
    rw [iterate]
    dsimp only
    split
    · rename_i hv
      exact ⟨T, ht, hv, by rw [read_store, sparseMul_int], le_rfl⟩
    · rename_i i j hv
      let M := (readTable (sweep (3/4) (change G T)).cols).submatrix id (Equiv.swap i j)
      have hm : IsUnit M := swap_isUnit (pass_unit _) i j
      obtain ⟨hd, hn⟩ := hdrop T ht i j hv
      have hf' : (3 / 4 : ℚ) ^ steps * P (T * M) < 1 := by
        rw [pow_succ, mul_assoc] at hf
        exact (mul_lt_mul_of_pos_left hd (by positivity : (0 : ℚ) < (3/4) ^ steps)).trans hf
      obtain ⟨N, hu, hev, heq, hfirst⟩ := ih (T * M) (ht.mul hm) hf'
      refine ⟨N, hu, hev, ?_, hfirst.trans hn⟩
      simp only [tabulate_eq, sparseChange_eq, sparseMul_int, ← change_mul]
      exact heq

/-- Consequences of a terminal certificate for an arbitrary original coordinate
vector. The comparison vector is pulled back through the accumulated unit. -/
private theorem certificate_bounds {G : QMat n} (hg : Valid G) {L N : ZMat n}
    (hu : IsUnit N) (hterm : (sweep (3/4) (change G N)).violation = none)
    (hout : L = N * readTable (sweep (3/4) (change G N)).cols)
    (hfirst : normSq (change G N) (first n) ≤ normSq G (first n)) :
    normSq (change G L) (first n) ≤ normSq G (first n) ∧
    ∀ z : Z n, z ≠ 0 → normSq (change G L) (first n) ≤
      (2 : ℚ) ^ n * normSq G z := by
  rw [hout, change_mul]
  refine ⟨by rw [sweep_first]; exact hfirst, ?_⟩
  intro z hz
  obtain ⟨V, hV⟩ := isUnit_iff_exists_inv.mp hu
  have he : N *ᵥ (V *ᵥ z) = z := by rw [mulVec_mulVec, hV, one_mulVec]
  have hn : V *ᵥ z ≠ 0 := by
    intro e
    rw [e, mulVec_zero] at he
    exact hz he.symm
  have hb := terminal_bound (hg.change hu) hterm (V *ᵥ z) hn
  rwa [normSq_change G N, he] at hb

/-- Scale once with the denominator of the *input*. Do not recompute the
denominator after each basis change. -/
def clearedPotential (G : QMat n) (T : ZMat n) : ℚ :=
  potential ((denominator G : ℚ) • change G T)

theorem clearedPotential_ge_one {G : QMat n} (hg : Valid G) (T : ZMat n)
    (ht : IsUnit T) : 1 ≤ clearedPotential G T := by
  have hd : (0 : ℚ) < denominator G := Nat.cast_pos.mpr (denominator_pos G)
  rw [clearedPotential, change_scale]
  exact potential_ge_one ((valid_dilate hg hd).change ht)
    (integral_change (denominator_integral G) T)

theorem clearedPotential_drop {G : QMat n} (hg : Valid G) (T : ZMat n) (ht : IsUnit T)
    (i j : Fin n) (hv : (sweep (3/4) (change G T)).violation = some (i, j)) :
    let M := (readTable (sweep (3/4) (change G T)).cols).submatrix id (Equiv.swap i j)
    clearedPotential G (T * M) < 3 / 4 * clearedPotential G T ∧
      normSq (change G (T * M)) (first n) ≤ normSq (change G T) (first n) := by
  let M := (readTable (sweep (3/4) (change G T)).cols).submatrix id (Equiv.swap i j)
  have hm : IsUnit M := swap_isUnit (pass_unit _) i j
  have hd : (0 : ℚ) < denominator G := Nat.cast_pos.mpr (denominator_pos G)
  obtain ⟨hpot, hfirst⟩ := violation_drop (hg.change ht) hv
  dsimp only
  simp only [clearedPotential, change_mul]
  refine ⟨?_, hfirst⟩
  rw [potential_scale ((hg.change ht).change hm) hd, potential_scale (hg.change ht) hd,
    mul_left_comm (3 / 4 : ℚ)]
  exact mul_lt_mul_of_pos_left hpot (pow_pos hd _)

/-- Exact budget used by `run` on the initial table. -/
theorem fuel_sufficient {G : QMat n} (hg : Valid G) :
    (3 / 4 : ℚ) ^ fuel G * clearedPotential G 1 < 1 := by
  have hx := (show (0 : ℚ) ≤ 1 by norm_num).trans
    (clearedPotential_ge_one hg 1 isUnit_one)
  simp only [clearedPotential, change_one] at hx
  simp only [fuel, tabulate_eq, clearedPotential, change_one]
  exact geometric_fuel hx

/-- The actual LLL output comes from a terminal sweep of a unimodularly
equivalent Gram matrix, with no increase of the leading squared norm. -/
theorem lll_terminal {G : QMat n} (hg : Valid G) :
    ∃ N : ZMat n, IsUnit N ∧
      (sweep (3/4) (change G N)).violation = none ∧
      lll G = N * readTable (sweep (3/4) (change G N)).cols ∧
      normSq (change G N) (first n) ≤ normSq G (first n) := by
  simpa only [lll, run, tabulate_eq, change_one] using
    iterate_terminal G (clearedPotential G) (clearedPotential_ge_one hg)
      (clearedPotential_drop hg) (fuel G) 1 isUnit_one (fuel_sufficient hg)

theorem lll_bounds {G : QMat n} (hg : Valid G) :
    normSq (change G (lll G)) (first n) ≤ normSq G (first n) ∧
    ∀ z : Z n, z ≠ 0 → normSq (change G (lll G)) (first n) ≤
      (2 : ℚ) ^ n * normSq G z := by
  obtain ⟨N, hu, hterm, hout, hfirst⟩ := lll_terminal hg
  exact certificate_bounds hg hu hterm hout hfirst

theorem initial : DLog.ReductionSpec.Initial := by
  intro n G hg
  exact (lll_bounds hg).2

theorem preserves : DLog.ReductionSpec.Preserves := by
  intro n G hg hhead z hz
  have hn : lll G *ᵥ z ≠ 0 := by
    intro he
    exact hz (mulVec_injective_of_isUnit (lll_isUnit G) (he.trans (mulVec_zero _).symm))
  rw [normSq_change G (lll G) z]
  exact (lll_bounds hg).1.trans (hhead _ hn)

end DLog.RationalLLL
