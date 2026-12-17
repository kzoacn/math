import ECSolve.Det
import ECSolve.IntegralPack
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Polynomial bounds on every rational minor

Clear one denominator per row, multiply these denominators to recover
the determinant denominator, and use the Leibniz formula only for a
bound on the signed numerator. This estimate applies to every square
submatrix at once. The bound does not count any permutations as program
steps.
-/

namespace ECSolve.Det

open Integral TraceCRT.BinaryPT

variable {n k H : ℕ}

theorem integer_bound {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ i j, (A i j).natAbs ≤ 2^H) :
    A.det.natAbs ≤ 2^((n + H)*n) := by
  let h : ℤ →* ℕ := ⟨⟨Int.natAbs, rfl⟩, Int.natAbs_mul⟩
  rw [Matrix.det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ _i : Fin n, 2^H := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Int.cast_id, Int.natAbs_mul]
      have hu : (Equiv.Perm.sign σ : ℤ).natAbs = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he <;> rw [he] <;> rfl
      rw [hu, one_mul]
      change h (∏ i, A (σ i) i) ≤ _
      rw [map_prod]
      exact Finset.prod_le_prod' fun i _ => hA (σ i) i
    _ = n.factorial * (2^H)^n := by simp [Fintype.card_perm]
    _ ≤ (2^n)^n * (2^H)^n := Nat.mul_le_mul_right _ <|
      n.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
    _ = _ := by rw [← mul_pow, ← pow_add, ← pow_mul]

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

private theorem clear_row {v : Fin n → ℚ} (hv : ∀ j, RatBound (v j) H) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(H*n) ∧ ∀ j, ∃ z : ℤ,
      z.natAbs ≤ 2^(H*n+H) ∧ (z : ℚ) = d * v j := by
  let d := ∏ j, (v j).den
  have hd : d ≤ 2^(H*n) := by
    have h : d ≤ ∏ _j : Fin n, 2^H := Finset.prod_le_prod' fun j _ => (hv j).den
    simpa [pow_mul] using h
  refine ⟨d, Finset.prod_pos (fun j _ => (v j).den_pos), hd, ?_⟩
  intro j
  obtain ⟨c,hc⟩ : (v j).den ∣ d :=
    Finset.dvd_prod_of_mem (fun k => (v k).den) (Finset.mem_univ j)
  refine ⟨c * (v j).num, ?_, ?_⟩
  · have hl : c ≤ d := hc.symm ▸ Nat.le_mul_of_pos_left _ (v j).den_pos
    rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
    exact Nat.mul_le_mul (hl.trans hd) (hv j).num
  · rw [hc, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm _ (c : ℚ),
      mul_assoc, Rat.den_mul_eq_num]

def detBits (n H : ℕ) := (n + (H*n + H))*n

theorem detBits_mono (hk : k ≤ n) : detBits k H ≤ detBits n H :=
  Nat.mul_le_mul (Nat.add_le_add hk (Nat.add_le_add_right (Nat.mul_le_mul_left H hk) _)) hk

theorem detBits_small {I : Type} {X : I → Tree} {r h : I → ℕ}
    (hr : Small X r) (hh : Small X h) :
    Small X (fun i => detBits (r i) (h i)) :=
  (hr.add ((hh.mul hr).add hh)).mul hr

theorem rational_bound {M : Square n} (hM : ∀ i j, RatBound (M i j) H) :
    RatBound M.det (detBits n H) := by
  choose d hp hd hrow using fun i => clear_row (hM i)
  choose f hf he using hrow
  let Z : Matrix (Fin n) (Fin n) ℤ := Matrix.of f
  let D := ∏ i, d i
  have hD : 0 < D := Finset.prod_pos fun i _ => hp i
  have hc : Z.map (fun z => (z : ℚ)) = Matrix.of (fun i j => (d i : ℚ) * M i j) :=
    Matrix.ext fun i j => he i j
  have hq : mkRat Z.det D = M.det := by
    rw [Rat.mkRat_eq_div, div_eq_iff (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0),
      Int.cast_det, hc, Matrix.det_mul_column (fun i => (d i : ℚ)), mul_comm]
    simp only [D, Nat.cast_prod]
  rw [← hq]
  refine RatBound.of_mkRat (integer_bound (A := Z) hf) ?_ hD
  calc
    D ≤ ∏ _i : Fin n, 2^(H*n) := Finset.prod_le_prod' fun i _ => hd i
    _ = 2^(H*n*n) := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    _ ≤ 2^detBits n H := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

theorem minor_bound {M : Square n} (hM : ∀ i j, RatBound (M i j) H) (hk : k ≤ n)
    (e f : Fin k → Fin n) : RatBound (M.submatrix e f).det (detBits n H) :=
  (rational_bound (M := M.submatrix e f) (fun i j => hM (e i) (f j))).mono (detBits_mono hk)

theorem neg_bound {x : ℚ} (hx : RatBound x H) : RatBound (-x) H := by
  constructor
  · rw [Rat.neg_num, Int.natAbs_neg]
    exact hx.num
  · rw [Rat.neg_den]
    exact hx.den

theorem unscale_bound {x z : ℚ} (hx : RatBound (z*x) H)
    (hz : RatBound z H) (hn : z ≠ 0) : RatBound x (H+H) := by
  have hi : RatBound z⁻¹ H := by
    have he := Rat.den_inv_of_ne_zero (inv_ne_zero hn)
    rw [inv_inv] at he
    exact ⟨he.symm.trans_le hz.den, (Rat.den_inv_of_ne_zero hn).trans_le hz.num⟩
  simpa only [← mul_assoc, inv_mul_cancel₀ hn, one_mul] using hi.mul hx

end ECSolve.Det
