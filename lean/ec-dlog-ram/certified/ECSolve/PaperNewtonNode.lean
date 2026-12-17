import ECSolve.PaperNewtonPack

/-! Node evaluation using only nonnegative powers of field elements.
The two truncated series may vanish independently. -/
noncomputable section
namespace ECSolve.FineDigits.Newton
open ECIdentity Joint Finset Polynomial
variable {K ι : Type*} [Field K] [Fintype ι] {a n : ℕ}

def scalar (J : ℕ) (f g : Index n → K) (x : Fin n → ℤ) : K :=
  ∏ i, (f i ^ (basis x i + J).toNat * g i ^ J)

theorem vanishes {L : ℕ} (f g : Index n → K) {x : Fin n → ℤ}
    (hx : ∀ i, (x i).natAbs ≤ L) (i : Index n) (h : f i = 0 ∨ g i = 0) :
    scalar (L^2+2) f g x = 0 := by
  refine prod_eq_zero (mem_univ i) ?_
  have := basis_bound hx i
  rcases h with h|h
  · rw [h,zero_pow (by omega),zero_mul]
  · rw [h,zero_pow (by omega),mul_zero]

def base (z : K) (M : ℕ) (U : (PowerSeries K)ˣ) (v : (Fin n → ℤ) → ℤ)
    (i : Index n) := eval z (PowerSeries.trunc (M+1) (U^coeff v i).val)

def dual (z : K) (M : ℕ) (U : (PowerSeries K)ˣ) (v : (Fin n → ℤ) → ℤ)
    (i : Index n) := eval z (PowerSeries.trunc (M+1) ((U^coeff v i)⁻¹).val)

theorem sample (z : K) (M J : ℕ) (U : (PowerSeries K)ˣ) (v : (Fin n → ℤ) → ℤ)
    (x : Fin n → ℤ) :
    eval z (representative M J U v x) = scalar J (base z M U v) (dual z M U v) x := by
  simp [representative,component,eval_prod,scalar,base,dual]

theorem monomial {z : K} (hz : z ≠ 0) (r L : ℕ) {u : (Fin n → ℤ) → ℤ}
    (hu : Poly id 2 u) {x : Fin n → ℤ} (hx : ∀ i, (x i).natAbs ≤ L) :
    z ^ ((r:ℤ)*u x) = scalar (L^2+2) (fun i => z ^ ((r:ℤ)*coeff u i))
      (fun i => (z ^ ((r:ℤ)*coeff u i))⁻¹) x := by
  have hp (i : Index n) :
      (z ^ ((r:ℤ)*coeff u i)) ^ (basis x i + ↑(L^2+2 : ℕ)).toNat *
      ((z ^ ((r:ℤ)*coeff u i))⁻¹) ^ (L^2+2) =
      z ^ ((r:ℤ) * (coeff u i * basis x i)) := by
    have hi := basis_bound hx i
    have hn := zpow_ne_zero ((r:ℤ)*coeff u i) hz
    rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),zpow_add₀ hn,zpow_natCast,
      mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hn),mul_one,← zpow_mul,mul_assoc]
  unfold scalar
  simp_rw [hp]
  rw [← formula hu x,mul_sum]
  generalize (univ : Finset (Index n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,zpow_add₀ hz,ih]

variable (A : Bases (PowerSeries K) ι a) (V : (PowerSeries K)ˣ)
    (r M L : ℕ) (u : (Fin n → ℤ) → ℤ) (e : Tag ι a → (Fin n → ℤ) → ℤ)

def node (z : K) (x : Fin n → ℤ) :=
  scalar (L^2+2) (fun i => z ^ ((r:ℤ)*coeff u i))
    (fun i => (z ^ ((r:ℤ)*coeff u i))⁻¹) x *
  scalar (L^2+2) (base z M V u) (dual z M V u) x *
  ∏ i, scalar (L^2+2) (base z M (bases A i) (e i)) (dual z M (bases A i) (e i)) x

theorem node_correct {z : K} (hz : z ≠ 0) (hu : Poly id 2 u)
    {x : Fin n → ℤ} (hx : ∀ i, (x i).natAbs ≤ L) (ht : 0 ≤ u x) :
    eval z (term A V r M L u e x) = node A V r M L u e z x := by
  unfold term node
  rw [eval_mul,eval_mul,eval_pow,eval_X,← monomial hz r L hu hx,← zpow_natCast,
    Nat.cast_mul,Int.toNat_of_nonneg ht,eval_prod]
  simp_rw [sample]

theorem separated {Z I : Type*} [Fintype I] {z : K} (hz : z ≠ 0)
    (hu : Poly id 2 u) (pack : Z → Fin n → ℤ) (S : Finset Z) (c : I → Z → K)
    (hx : ∀ p ∈ S, (∑ i, c i p) ≠ 0 → ∀ j, (pack p j).natAbs ≤ L)
    (ht : ∀ p ∈ S, (∑ i, c i p) ≠ 0 → 0 ≤ u (pack p)) :
    eval z (∑ p ∈ S, C (∑ i, c i p) * term A V r M L u e (pack p)) =
      ∑ i, ∑ p ∈ S, c i p * node A V r M L u e z (pack p) := by
  rw [eval_finsetSum,sum_comm (s := (univ : Finset I))]
  refine sum_congr rfl fun p h => ?_
  rw [eval_mul,eval_C,← sum_mul]
  by_cases hc : (∑ i, c i p) = 0
  · simp [hc]
  rw [node_correct _ _ _ _ _ _ _ hz hu (hx p h hc) (ht p h hc)]
end ECSolve.FineDigits.Newton
