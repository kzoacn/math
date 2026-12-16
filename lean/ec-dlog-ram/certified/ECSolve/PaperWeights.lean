import ECSolve.PaperGeometric

/-! # Streaming a single coefficient of a geometric interpolant -/

namespace ECSolve.Geometric
open Polynomial Finset
variable {F : Type*} [Field F] (ξ : F)

def node (i : ℕ) := (ξ^i)⁻¹
def term (j i : ℕ) := if i = j then 1 else 1 - ξ^i / ξ^j
def denom (N j : ℕ) := ∏ i ∈ range N, term ξ j i


theorem denom_rec (hξ : ξ ≠ 0) {N j : ℕ} (hj : j+1 < N) :
    denom ξ N (j+1) * (1 - ξ^(N-1) / ξ^j) =
      denom ξ N j * (1 - 1 / ξ^(j+1)) := by
  cases N with
  | zero => omega
  | succ n =>
    have hs (i : ℕ) : term ξ (j+1) (i+1) = term ξ j i := by
      simp only [term, Nat.succ.injEq, pow_succ, mul_div_mul_right _ _ hξ]
    unfold denom
    rw [prod_range_succ', prod_range_succ (term ξ j)]
    simp only [hs, Nat.add_sub_cancel]
    rw [show term ξ j n = 1 - ξ^n / ξ^j from ite_eq_right (by omega),
      show term ξ (j+1) 0 = 1 - 1 / ξ^(j+1) by simp [term]]
    ring

def Separated (N : ℕ) := Set.InjOn (fun i : ℕ => ξ^i) ↑(range (N+1))

variable {ξ} {N : ℕ}

theorem Separated.ne (h : Separated ξ N) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hne : i ≠ j) : ξ^i ≠ ξ^j :=
  fun he => hne (h (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) he)

theorem Separated.unit (h : Separated ξ N) {i : ℕ} (hi : i ≤ N) (hp : i ≠ 0) :
    1 - ξ^i ≠ 0 := sub_ne_zero.mpr (by simpa using h.ne (Nat.zero_le N) hi (Ne.symm hp))

theorem Separated.ratio (h : Separated ξ N) (hξ : ξ ≠ 0) {i j : ℕ}
    (hi : i ≤ N) (hj : j ≤ N) (hne : i ≠ j) : 1 - ξ^i / ξ^j ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  exact h.ne hi hj hne ((div_eq_iff (pow_ne_zero _ hξ)).mp he.symm |>.trans (one_mul _))

theorem Separated.denom_ne (h : Separated ξ N) (hξ : ξ ≠ 0) {j : ℕ} (hj : j < N) :
    denom ξ N j ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  rw [term]
  split
  · exact one_ne_zero
  · exact h.ratio hξ (mem_range.mp hi).le hj.le (by assumption)

theorem basis_factor (hξ : ξ ≠ 0) (i j : ℕ) :
    Lagrange.basisDivisor (node ξ j) (node ξ i) =
      C ((1 - ξ^i / ξ^j)⁻¹) * factor ξ i := by
  have hi := pow_ne_zero i hξ
  have he : 1 - ξ^i / ξ^j = (-ξ^i) * (node ξ j - node ξ i) := by
    unfold node
    rw [div_eq_mul_inv, mul_sub, neg_mul, neg_mul, mul_inv_cancel₀ hi]
    ring
  have hf : factor ξ i = C (-ξ^i) * (X - C (node ξ i)) := by
    rw [mul_sub, ← map_mul, show -ξ^i * node ξ i = -1 by
      rw [node, neg_mul, mul_inv_cancel₀ hi]]
    simp [factor, sub_eq_add_neg, add_comm]
  rw [Lagrange.basisDivisor, he, hf, mul_inv_rev, ← mul_assoc, ← map_mul,
    mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hi), mul_one]

theorem basis_eq (hξ : ξ ≠ 0) (N j : ℕ) :
    Lagrange.basis (range N) (node ξ) j = C (denom ξ N j)⁻¹ * omitAt ξ N j := by
  rw [Lagrange.basis, denom, ← prod_erase (range N) (show term ξ j j = 1 by simp [term]),
    ← prod_inv_distrib, _root_.map_prod, omitAt, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  rw [term, ite_eq_right (mem_erase.mp hi).1, basis_factor hξ]

variable (ξ)

def productCoeff (N : ℕ) : ℕ → F
  | 0 => 1
  | m+1 => (ξ^N - ξ^m) * productCoeff N m / (1-ξ^(m+1))

def start (N m : ℕ) (p : F) : F × F :=
  ((ξ^m - ξ^N) * p / (1 - ξ^N), denom ξ N 0)

def advance (N m : ℕ) (p : F) (j : ℕ) (s : F × F) : F × F :=
  (((ξ^(j+1)-1) * ξ^m * s.1 + (ξ^m-ξ^N)*p) / (ξ^(j+1)-ξ^N),
    s.2 * (1 - 1 / ξ^(j+1)) / (1 - ξ^(N-1) / ξ^j))

variable {ξ}

theorem product_correct (h : Separated ξ N) {m : ℕ} (hm : m ≤ N) :
    productCoeff ξ N m = (full ξ N).coeff m := by
  induction m with
  | zero => rw [productCoeff, full_zero]
  | succ m ih =>
    rw [productCoeff, ih (by omega), div_eq_iff (h.unit hm (by omega)), mul_comm _ (1-_)]
    exact (product_step ξ N m).symm

theorem advance_correct (h : Separated ξ N) (hξ : ξ ≠ 0) {j : ℕ} (hj : j+1 < N) (m : ℕ) :
    advance ξ N m ((full ξ N).coeff m) j ((omitAt ξ N j).coeff m, denom ξ N j) =
      ((omitAt ξ N (j+1)).coeff m, denom ξ N (j+1)) := by
  apply Prod.ext
  · exact (div_eq_iff (sub_ne_zero.mpr (h.ne hj.le le_rfl hj.ne))).mpr
      ((next ξ hj m).symm.trans (mul_comm _ _))
  · exact (div_eq_iff (h.ratio hξ (Nat.sub_le N 1) (by omega) (by omega))).mpr
      (denom_rec ξ hξ hj).symm

variable (ξ)

/-- The accumulator reads one sample per iteration. The final sample
does not advance the state past the last node. -/
def stream (N m : ℕ) (p : F) (f : ℕ → F) (j : ℕ) (s : F × F) (acc : F) : ℕ → F
  | 0 => acc
  | count+1 =>
    let a := acc + f j * (s.1 / s.2)
    if count = 0 then a
    else stream N m p f (j+1) (advance ξ N m p j s) a count

def coefficient (N m : ℕ) (f : ℕ → F) :=
  let p := productCoeff ξ N m
  stream ξ N m p f 0 (start ξ N m p) 0 N

variable {ξ}

theorem stream_correct (h : Separated ξ N) (hξ : ξ ≠ 0) (m : ℕ) (f : ℕ → F)
    (count j : ℕ) (acc : F) (hc : j + count ≤ N) :
    stream ξ N m ((full ξ N).coeff m) f j ((omitAt ξ N j).coeff m, denom ξ N j) acc count =
      acc + ∑ i ∈ range count, f (j+i) *
        (Lagrange.basis (range N) (node ξ) (j+i)).coeff m := by
  induction count generalizing j acc with
  | zero => simp [stream]
  | succ count ih =>
    rw [stream, sum_range_succ', Nat.add_zero, basis_eq hξ, coeff_C_mul]
    split
    · subst count
      simp [div_eq_mul_inv, mul_comm]
    · rw [advance_correct h hξ (by omega), ih _ _ (by omega)]
      have ee : (∑ i ∈ range count, f (j+(i+1)) * (Lagrange.basis (range N) (node ξ) (j+(i+1))).coeff m) = (∑ i ∈ range count, f (j+1+i) * (Lagrange.basis (range N) (node ξ) (j+1+i)).coeff m) := by
        apply sum_congr rfl
        intro i _
        rw [show j+(i+1) = j+1+i by omega]
      rw [ee, div_eq_mul_inv]
      ac_rfl

theorem coefficient_eq (h : Separated ξ N) (hξ : ξ ≠ 0) {m : ℕ} (hm : m < N)
    (f : ℕ → F) :
    coefficient ξ N m f = (Lagrange.interpolate (range N) (node ξ) f).coeff m := by
  have hn : 0 < N := by omega
  have he : start ξ N m ((full ξ N).coeff m) = ((omitAt ξ N 0).coeff m, denom ξ N 0) := by
    refine Prod.ext ?_ rfl
    exact (div_eq_iff (h.unit le_rfl hn.ne')).mpr
      ((initial ξ hn m).symm.trans (mul_comm _ _))
  simp only [coefficient, product_correct h hm.le, he, stream_correct h hξ m f N 0 0
    (by omega), zero_add, Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul]

theorem recover (h : Separated ξ N) (hξ : ξ ≠ 0) {m : ℕ} (hm : m < N)
    (p : F[X]) (hp : p.degree < N) :
    coefficient ξ N m (fun j => p.eval (node ξ j)) = p.coeff m := by
  have hi : Set.InjOn (node ξ) ↑(range N) := by
    intro i hi j hj he
    exact h (mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)))
      (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self _))) (inv_injective he)
  rw [coefficient_eq h hξ hm, ← Lagrange.eq_interpolate hi (by simpa using hp)]

end ECSolve.Geometric
