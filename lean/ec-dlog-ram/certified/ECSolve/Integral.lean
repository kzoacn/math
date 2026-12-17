import ECSolve.IntegralBasis
import RawMoment
import UnitPhase

/-!
# Executable rational tensor quadrature for a Gaussian Taylor integral

Only rational pairs are used by the evaluation code. The multivariate
polynomial, integration and complex embedding appear in the specification.
An exponent of degree two requires D = 2N for an order-N Taylor sum.
-/

namespace ECSolve.Integral

open Finset BinaryEC BinaryEC.Moment BinaryEC.ThetaBox

abbrev Pair := ℚ × ℚ

/-- Real scaling of a complex rational number. -/
def scale (q : ℚ) (x : Pair) : Pair := (q * x.1, q * x.2)

/-- Complex multiplication of two rational pairs. -/
def times (x y : Pair) : Pair := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def power (x : Pair) : ℕ → Pair
  | 0 => (1,0)
  | j+1 => times (power x j) x

def taylorTerm (x : Pair) (j : ℕ) : Pair :=
  scale (1 / (j.factorial : ℚ)) (power x j)

def taylor (x : Pair) (N : ℕ) : Pair :=
  ∑ j ∈ range (N+1), taylorTerm x j

variable {α : Type*} {D : ℕ}

/-- Rational grid point. -/
def point (v : α → Fin (D+1)) : α → ℚ := fun i => node (v i)

variable [Fintype α]

def tensorWeight (v : α → Fin (D+1)) : ℚ := ∏ i, weight (v i)

def summand (r : ℚ) (N : ℕ) (f : (α → ℚ) → Pair) (v : α → Fin (2*N+1)) : Pair :=
  scale (tensorWeight v) (taylor (scale r (f (point v))) N)

variable [DecidableEq α]

def evalAt (r : ℚ) (N : ℕ) (f : (α → ℚ) → Pair) : Pair :=
  ∑ v : α → Fin (2*N+1), summand r N f v

/-- The order and rational scale used by the analytic certificate. -/
def eval (P : ℕ) (f : (α → ℚ) → Pair) : Pair :=
  evalAt (ThetaPoisson.piApprox P) (2^22*P) f

theorem scale_formula (q : ℚ) (x : Pair) :
    embed (embedPair (scale q x)) = (q : ℂ) * embed (embedPair x) := by
  rw [pair_formula, pair_formula]
  simp only [scale, Rat.cast_mul]
  ring

theorem times_formula (x y : Pair) :
    embed (embedPair (times x y)) = embed (embedPair x) * embed (embedPair y) := by
  rw [pair_formula, pair_formula, pair_formula]
  simp only [times, Rat.cast_mul, Rat.cast_sub, Rat.cast_add]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem power_formula (x : Pair) (j : ℕ) :
    embed (embedPair (power x j)) = embed (embedPair x) ^ j := by
  induction j with
  | zero => simp [power, pair_formula]
  | succ j ih => rw [power, times_formula, ih, pow_succ]

theorem taylor_formula (x : Pair) (N : ℕ) :
    embed (embedPair (taylor x N)) =
      ∑ j ∈ range (N+1), embed (embedPair x) ^ j / (j.factorial : ℂ) := by
  rw [taylor, map_sum, map_sum]
  apply sum_congr rfl
  intro j _
  rw [taylorTerm, scale_formula, power_formula, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast, one_div, div_eq_mul_inv, mul_comm]

/-- Complex form of the scalar moment identity. -/
theorem weighted_power (D k : ℕ) (hk : k ≤ D) :
    (∑ i : Fin (D+1), (weight i : ℂ) * (node i : ℂ) ^ k) = beta k := by
  have he := congrArg (fun q : ℚ => (q : ℂ)) (integrate_power D k hk)
  simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
    Rat.cast_natCast, Rat.cast_inv, Rat.cast_add, Nat.cast_add, Nat.cast_one, beta, one_div] using he

/-- Tensor exactness on the rectangular multidegree bound. -/
theorem tensor_exact {p : MvPolynomial α ℂ} (h : Bounded ⊤ D p) :
    (∑ v : α → Fin (D+1), (tensorWeight v : ℂ) *
      MvPolynomial.eval (fun i => (point v i : ℂ)) p) = cube p := by
  induction h with
  | mono d a hd _ =>
    rw [cube_monomial]
    have he : (∏ i, beta (K := ℂ) (d i)) =
        ∑ v : α → Fin (D+1), ∏ i, (weight (v i) : ℂ) * (node (v i) : ℂ) ^ (d i) := by
      rw [← Fintype.prod_sum (fun i (j : Fin (D+1)) =>
        (weight j : ℂ) * (node j : ℂ) ^ (d i))]
      exact prod_congr rfl fun i _ => (weighted_power D (d i) (hd i)).symm
    rw [he, mul_sum]
    apply sum_congr rfl
    intro v _
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp),
      tensorWeight, Rat.cast_prod, prod_mul_distrib, mul_left_comm]
    rfl
  | add _ _ ih₁ ih₂ =>
    simp only [map_add, mul_add, sum_add_distrib, ih₁, ih₂]

omit [DecidableEq α] in
theorem quadratic_bounded (A : Matrix α α ℂ) (u : α → ℂ) (c : ℂ) :
    Bounded ⊤ 2 (quadratic A u c) := by
  simpa only [map_one, one_mul] using
    bounded_scaled_quadratic A u c (R := ⊤) 1
      (fun _ _ => trivial) (fun _ => trivial) trivial

omit [Fintype α] [DecidableEq α] in
theorem taylor_bounded {p : MvPolynomial α ℂ} (hp : Bounded ⊤ 2 p) (N : ℕ) :
    Bounded ⊤ (2*N) (∑ j ∈ range (N+1), term p j) := by
  refine Bounded.sum _ _ fun j hj => ?_
  have hle : 0 + 2*j ≤ 2*N := by
    rw [Nat.zero_add]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hj))
  exact Bounded.mono_degree hle (.mul (.const trivial) (hp.pow j))

/-- Quadrature evaluates the integral of any order-N Taylor polynomial
whose exponent has a quadratic presentation. Only agreement on the grid
is used. -/
theorem evalAt_integral {r : ℚ} {N : ℕ} {f : (α → ℚ) → Pair}
    {F : (α → ℝ) → ℂ} {p : MvPolynomial α ℂ}
    (hf : ∀ v : α → Fin (2*N+1), embed (embedPair (f (point v))) =
      F (fun i => (point v i : ℝ)))
    (hp : Bounded ⊤ 2 p)
    (he : ∀ x, ((r : ℝ) : ℂ) * F x = atReal p x) :
    embed (embedPair (evalAt r N f)) =
      ∫ x in Set.Icc (0 : α → ℝ) 1,
        ∑ j ∈ range (N+1), (((r : ℝ) : ℂ) * F x)^j / (j.factorial : ℂ) := by
  calc
    _ = cube (∑ j ∈ range (N+1), term p j) := by
      rw [evalAt, map_sum, map_sum, ← tensor_exact (taylor_bounded hp N)]
      apply sum_congr rfl
      intro v _
      rw [summand, scale_formula, taylor_formula, scale_formula, hf v,
        ← Complex.ofReal_ratCast r, he, map_sum]
      simp only [atReal, Complex.ofReal_ratCast, Moment.eval_term]
    _ = _ := by
      rw [cube_eq_integral]
      simp only [he, atReal, map_sum, Moment.eval_term]

/-- Agreement with an analytic certificate at arbitrary rational scale
and Taylor order. -/
theorem evalAt_correct {r : ℚ} {P N : ℕ} {δ : ℝ} {z : ℂ}
    {f : (α → ℚ) → Pair} {F : (α → ℝ) → ℂ}
    (hf : ∀ x, embed (embedPair (f x)) = F (fun i => (x i : ℝ)))
    (hcert : ThetaPoisson.Certificate F r P N δ z) :
    embed (embedPair (evalAt r N f)) = z := by
  rw [hcert.taylor_value]
  obtain ⟨Q,u,c,_,he,_⟩ := hcert
  exact evalAt_integral (fun v => hf (point v)) (quadratic_bounded _ _ _) he

/-- The computed rational pair gives exactly the certified value. -/
theorem eval_correct {P : ℕ} {z : ℂ} {f : (α → ℚ) → Pair} {F : (α → ℝ) → ℂ}
    (hf : ∀ x, embed (embedPair (f x)) = F (fun i => (x i : ℝ)))
    (hcert : ThetaPoisson.Certificate F (ThetaPoisson.piApprox P) P (2^22*P)
      (1/2^(50*P)) z) :
    embed (embedPair (eval P f)) = z :=
  evalAt_correct hf hcert

/-- Instantiation of the complete certificate for the computed pair. -/
theorem eval_certificate {P : ℕ} {f : (α → ℚ) → Pair} {F : (α → ℝ) → ℂ}
    (hf : ∀ x, embed (embedPair (f x)) = F (fun i => (x i : ℝ)))
    (hF : ThetaPoisson.GaussianQuadratic F)
    (hb : ∀ x ∈ Set.Icc (0 : α → ℝ) 1, (F x).re ≤ 0 ∧ ‖F x‖ ≤ 20000*(P : ℝ)) :
    ThetaPoisson.Certificate F (ThetaPoisson.piApprox P) P (2^22*P)
      (1/2^(50*P)) (embed (embedPair (eval P f))) := by
  obtain ⟨hr,hu,he⟩ := ThetaPoisson.piApprox_spec P
  obtain ⟨z,hz⟩ := hF.certified hr hu he.le le_rfl hb
  rw [eval_correct hf hz]
  exact hz

theorem eval_error {P : ℕ} {f : (α → ℚ) → Pair} {F : (α → ℝ) → ℂ}
    (hf : ∀ x, embed (embedPair (f x)) = F (fun i => (x i : ℝ)))
    (hF : ThetaPoisson.GaussianQuadratic F)
    (hb : ∀ x ∈ Set.Icc (0 : α → ℝ) 1, (F x).re ≤ 0 ∧ ‖F x‖ ≤ 20000*(P : ℝ))
    (hp : 0 < P) :
    ‖ThetaPoisson.trueIntegral F - embed (embedPair (eval P f))‖ ≤ 1/(2 : ℝ)^(19*P) :=
  (eval_certificate hf hF hb).dyadic_error hp

end ECSolve.Integral
