import ECSolve.PaperWeights
import ECSolve.Pool
import ECSolve.PaperRate

/-!
# Finding geometric nodes without a generator oracle

The excluded candidates are zeros of X times the product of X^i - 1
for i from 1 to N. Testing N²+2 distinct elements therefore suffices.
-/

namespace ECSolve.Geometric
open Polynomial Finset Primary
variable {F : Type*} [Field F] {N : ℕ}

def test [DecidableEq F] (N : ℕ) (x : F) :=
  decide (x ≠ 0) && (List.range N).all (fun i => decide (x^(i+1) ≠ 1))

theorem test_iff [DecidableEq F] (x : F) :
    test N x = true ↔ x ≠ 0 ∧ ∀ i < N, x^(i+1) ≠ 1 := by
  simp [test, List.all_eq_true]

theorem separated_of_test [DecidableEq F] {x : F} (hx : test N x = true) :
    x ≠ 0 ∧ Separated x N := by
  obtain ⟨h₀,h⟩ := (test_iff x).mp hx
  have aux (i j : ℕ) (hi : i < j) (hj : j ≤ N) : x^i ≠ x^j := by
    intro e
    apply h (j-i-1) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero i h₀)
    rw [← pow_add, show i+(j-i-1+1) = j by omega, mul_one, e]
  refine ⟨h₀, fun i hi j hj e => ?_⟩
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  exact le_antisymm (le_of_not_gt fun hg => aux j i hg (by omega) e.symm)
    (le_of_not_gt fun hg => aux i j hg (by omega) e)

theorem find_node [DecidableEq F] (xs : List F) (hn : xs.Nodup)
    (hl : N^2 + 2 ≤ xs.length) :
    ∃ x, xs.find? (test N) = some x ∧ x ≠ 0 ∧ Separated x N := by
  cases he : xs.find? (test N) with
  | some x => exact ⟨x,rfl,separated_of_test (List.find?_some he)⟩
  | none =>
    let P : F[X] := X * ∏ i ∈ range N, (X^(i+1) - C (1:F))
    have hp : P ≠ 0 := mul_ne_zero X_ne_zero
      (prod_ne_zero_iff.mpr fun i _ => X_pow_sub_C_ne_zero (Nat.succ_pos i) _)
    have hd : P.natDegree ≤ 1 + N^2 := by
      refine natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le ?_)
      apply (natDegree_prod_le _ _).trans
      calc
        _ ≤ ∑ _i ∈ range N, N := sum_le_sum fun i hi => by
          rw [natDegree_X_pow_sub_C]
          exact mem_range.mp hi
        _ = _ := by simp [sq]
    exfalso
    apply hp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P xs.toFinset _ (by
      rw [List.toFinset_card_of_nodup hn]; omega)
    intro x hx
    by_contra hne
    apply List.find?_eq_none.mp he x (List.mem_toFinset.mp hx)
    rw [test_iff]
    simp only [P, eval_mul, eval_X, eval_prod, eval_sub, eval_pow, eval_C] at hne
    exact ⟨left_ne_zero_of_mul hne, fun i hi => sub_ne_zero.mp
      (prod_ne_zero_iff.mp (right_ne_zero_of_mul hne) i (mem_range.mpr hi))⟩

def choose (B : Presentation) (N : ℕ) := (B.pool (N^2+2)).find? (test N)

theorem choose_correct (B : Presentation) (hq : N^2+2 ≤ B.q) :
    ∃ x, choose B N = some x ∧ x ≠ 0 ∧ Separated x N :=
  find_node _ (B.pool_distinct hq) (B.pool_length _).ge

theorem readout (B : Presentation) (hq : N^2+2 ≤ B.q) :
    ∃ x, choose B N = some x ∧ ∀ (p : B.K[X]) (_ : p.degree < N) (m : ℕ), m < N →
      coefficient x N m (fun j => p.eval (node x j)) = p.coeff m := by
  obtain ⟨x,he,hx,hs⟩ := choose_correct B hq
  exact ⟨x,he,fun p hp _ hm => recover hs hx hm p hp⟩

end ECSolve.Geometric
