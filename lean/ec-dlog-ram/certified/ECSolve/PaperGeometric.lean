import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Geometric interpolation, §8.1

For nodes ξ^(-j), the numerator of a Lagrange basis polynomial is
the product with factor j removed. We compute a fixed coefficient of
successive numerators using one shared product coefficient.
-/

namespace ECSolve.Geometric
open Polynomial Finset
variable {F : Type*} [Field F] (ξ : F)

noncomputable def factor (j : ℕ) : F[X] := 1 - C (ξ^j) * X
noncomputable def full (N : ℕ) := ∏ j ∈ range N, factor ξ j
noncomputable def omitAt (N j : ℕ) := ∏ i ∈ (range N).erase j, factor ξ i

theorem coeff_step (p : F[X]) (j m : ℕ) :
    (factor ξ j * p).coeff (m+1) = p.coeff (m+1) - ξ^j * p.coeff m := by
  rw [factor, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul]

theorem coeff_zero (p : F[X]) (j : ℕ) :
    (factor ξ j * p).coeff 0 = p.coeff 0 := by
  rw [factor, sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul_zero,
    mul_zero, sub_zero]

theorem full_succ (N : ℕ) : full ξ (N+1) = factor ξ N * full ξ N := by
  rw [full, prod_range_succ, mul_comm]; rfl

theorem full_zero (N : ℕ) : (full ξ N).coeff 0 = 1 := by
  induction N with
  | zero => simp [full]
  | succ n ih => rw [full_succ, coeff_zero, ih]

theorem product_step (N m : ℕ) :
    (1-ξ^(m+1)) * (full ξ N).coeff (m+1) =
      (ξ^N-ξ^m) * (full ξ N).coeff m := by
  induction N generalizing m with
  | zero =>
    cases m <;> simp [full, coeff_one]
  | succ n ih =>
    rw [full_succ, coeff_step]
    cases m with
    | zero =>
      rw [coeff_zero]
      linear_combination ih 0
    | succ m =>
      rw [coeff_step]
      linear_combination ih (m+1) - ξ^(n+1) * ih m

theorem full_split {N j : ℕ} (hj : j < N) :
    full ξ N = factor ξ j * omitAt ξ N j :=
  (mul_prod_erase _ _ (mem_range.mpr hj)).symm

theorem omit_step {N j : ℕ} (hj : j < N) (m : ℕ) :
    (omitAt ξ N j).coeff (m+1) =
      (full ξ N).coeff (m+1) + ξ^j * (omitAt ξ N j).coeff m := by
  rw [full_split ξ hj, coeff_step, sub_add_cancel]

theorem omit_zero {N j : ℕ} (hj : j < N) : (omitAt ξ N j).coeff 0 = 1 := by
  rw [← full_zero ξ N, full_split ξ hj, coeff_zero]

theorem initial {N : ℕ} (hn : 0 < N) (m : ℕ) :
    (1-ξ^N) * (omitAt ξ N 0).coeff m = (ξ^m-ξ^N) * (full ξ N).coeff m := by
  induction m with
  | zero => rw [omit_zero ξ hn, full_zero, pow_zero]
  | succ m ih =>
    rw [omit_step ξ hn]
    linear_combination ih + product_step ξ N m

theorem next {N j : ℕ} (hj : j+1 < N) (m : ℕ) :
    (ξ^(j+1)-ξ^N) * (omitAt ξ N (j+1)).coeff m =
      (ξ^(j+1)-1) * ξ^m * (omitAt ξ N j).coeff m +
      (ξ^m-ξ^N) * (full ξ N).coeff m := by
  have h := Nat.lt_trans (Nat.lt_succ_self j) hj
  induction m with
  | zero => rw [omit_zero ξ hj, omit_zero ξ h, full_zero, pow_zero]; ring
  | succ m ih =>
    rw [omit_step ξ hj, omit_step ξ h]
    linear_combination ξ^(j+1) * ih + ξ^(j+1) * product_step ξ N m

end ECSolve.Geometric
