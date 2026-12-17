import ECSolve.PaperNodeChoiceTable

/-! Multiply by a known guard and cancel it after interpolation. The
guard can have positive valuation, including a zero uniformizer. -/
namespace ECSolve.NoShift
open Polynomial Finset
variable {F : Type*} [Field F] {D K : ℕ} {q f : ℕ → F} {Q P : F[X]}

def divide (q f : ℕ → F) (v : ℕ) : ℕ → List F
  | 0 => []
  | i+1 =>
    let xs := divide q f v i
    let a := xs.toArray
    let s := ∑ j ∈ range i, a[j]?.getD 0 * q (v+i-j)
    xs ++ [(f (v+i) - s)/q v]

theorem triangular (P Q : F[X]) (i : ℕ) :
    let v := Q.natTrailingDegree
    (P*Q).coeff (v+i) = (∑ j ∈ range i, P.coeff j * Q.coeff (v+i-j)) +
      P.coeff i * Q.coeff v := by
  dsimp only
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Eq.trans (b := ∑ j ∈ range (i+1), P.coeff j * Q.coeff (Q.natTrailingDegree+i-j))
    (sum_subset (range_mono (by omega)) ?_).symm ?_
  · intro j hj hj'
    rw [mem_range] at hj hj'
    rw [coeff_eq_zero_of_lt_natTrailingDegree
      (show Q.natTrailingDegree+i-j < Q.natTrailingDegree by omega),mul_zero]
  · rw [sum_range_succ,Nat.add_sub_cancel]

theorem divide_eq (hQ : Q ≠ 0) (hD : Q.natDegree ≤ D)
    (hq : ∀ i ≤ D+K, q i = Q.coeff i) (hf : ∀ i ≤ D+K, f i = (P*Q).coeff i) :
    divide q f Q.natTrailingDegree (K+1) = (List.range (K+1)).map P.coeff := by
  have hv := Q.natTrailingDegree_le_natDegree.trans hD
  suffices ∀ n ≤ K+1, divide q f Q.natTrailingDegree n = (List.range n).map P.coeff from
    this _ le_rfl
  intro n
  induction n with
  | zero => simp [divide]
  | succ i ih =>
    intro hi
    rw [divide,List.range_succ,List.map_append,List.map_singleton]
    dsimp only
    rw [ih (by omega),hf _ (by omega),hq _ (by omega),triangular]
    have hs : (∑ j ∈ range i, ((List.range i).map P.coeff)[j]?.getD 0 *
        q (Q.natTrailingDegree+i-j)) =
        ∑ j ∈ range i, P.coeff j * Q.coeff (Q.natTrailingDegree+i-j) := by
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      simp [List.getElem?_range hj,hq _ (by omega : Q.natTrailingDegree+i-j ≤ D+K)]
    simp only [List.getElem?_toArray]
    rw [hs,add_sub_cancel_left,mul_div_cancel_right₀ _ (coeff_natTrailingDegree_ne_zero.mpr hQ)]

variable [DecidableEq F]

def first (q : ℕ → F) (D : ℕ) :=
  ((List.range (D+1)).find? (fun i => decide (q i ≠ 0))).getD 0

theorem first_eq (hQ : Q ≠ 0) (hD : Q.natDegree ≤ D)
    (hq : ∀ i ≤ D, q i = Q.coeff i) : first q D = Q.natTrailingDegree := by
  have hv := Q.natTrailingDegree_le_natDegree.trans hD
  unfold first
  have hh : (List.range (D+1)).find? (fun i => decide (q i ≠ 0)) =
      some Q.natTrailingDegree := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨by simpa [hq _ hv] using hQ,Q.natTrailingDegree,by simp [hv],?_,?_⟩
    · simp
    · intro j hj
      simp [hq j (by omega),coeff_eq_zero_of_lt_natTrailingDegree hj]
  rw [hh]
  rfl

end ECSolve.NoShift
