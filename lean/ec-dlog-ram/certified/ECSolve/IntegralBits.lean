import ECSolve.IntegralSample
import ECSolve.IntegralWeight

/-!
# Bit bounds for Taylor terms, partial grid sums and final results

The bound is polynomial in the order, dimension and exponent heights.
It applies to a sum over any subset of grid points, including the empty
set. Thus there is no dependence of the bit bound on the number of
summands beyond the binary logarithm of that number.
-/

namespace ECSolve.Integral

open Finset BinaryEC BinaryEC.Moment BinaryEC.ThetaBox

variable {d B H N P : ℕ} {x : Pair}

def taylorDen (N d : ℕ) := N.factorial * d^N

def taylorDenBits (N H : ℕ) := N*N + H*N

def taylorMagnitudeBits (N B : ℕ) := (N+1) + B*N

def taylorBits (N H B : ℕ) := taylorDenBits N H + taylorMagnitudeBits N B

theorem taylor_denom (N : ℕ) (hd : Denom d H) :
    Denom (taylorDen N d) (taylorDenBits N H) :=
  (Denom.factorial N).mul (hd.pow N)

theorem power_height (hx : Height d B (embed (embedPair x))) {j : ℕ} (hj : j ≤ N) :
    Height (d^N) (B*N) (embed (embedPair (power x j))) := by
  rw [power_formula]
  exact ((hx.pow j).enlarge (pow_dvd_pow d hj)).mono (Nat.mul_le_mul_left B hj)

theorem power_size (hx : Height d B (embed (embedPair x))) (hd : Denom d H)
    {j : ℕ} (hj : j ≤ N) :
    PairBits (power x j) (H*N + B*N) :=
  (power_height hx hj).pair (hd.pow N)

theorem taylorTerm_height (hx : Height d B (embed (embedPair x))) {j : ℕ} (hj : j ≤ N) :
    Height (taylorDen N d) (B*N) (embed (embedPair (taylorTerm x j))) := by
  have hh := Height.inv_nat (Nat.factorial_pos j) (Nat.factorial_dvd_factorial hj)
  rw [taylorTerm, scale_formula, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div]
  simpa only [Nat.zero_add, taylorDen] using hh.mul (power_height hx hj)

theorem taylorTerm_size (hx : Height d B (embed (embedPair x))) (hd : Denom d H)
    {j : ℕ} (hj : j ≤ N) : PairBits (taylorTerm x j) (taylorDenBits N H + B*N) :=
  (taylorTerm_height hx hj).pair (taylor_denom N hd)

theorem taylorPartial_height (hx : Height d B (embed (embedPair x)))
    {s : Finset ℕ} (hs : s ⊆ range (N+1)) :
    Height (taylorDen N d) (taylorMagnitudeBits N B)
      (embed (embedPair (∑ j ∈ s, taylorTerm x j))) := by
  have hcard : s.card ≤ N+1 := (card_le_card hs).trans (card_range _).le
  rw [map_sum, map_sum]
  exact Height.sum s (hcard.trans Nat.lt_two_pow_self.le)
    (fun _ hj => taylorTerm_height hx (Nat.le_of_lt_succ (mem_range.mp (hs hj))))

theorem taylorPartial_size (hx : Height d B (embed (embedPair x))) (hd : Denom d H)
    {s : Finset ℕ} (hs : s ⊆ range (N+1)) :
    PairBits (∑ j ∈ s, taylorTerm x j) (taylorBits N H B) :=
  (taylorPartial_height hx hs).pair (taylor_denom N hd)

theorem taylor_height (hx : Height d B (embed (embedPair x))) (N : ℕ) :
    Height (taylorDen N d) (taylorMagnitudeBits N B)
      (embed (embedPair (taylor x N))) :=
  taylorPartial_height hx (Finset.Subset.refl _)

theorem taylor_size (hx : Height d B (embed (embedPair x))) (hd : Denom d H) (N : ℕ) :
    PairBits (taylor x N) (taylorBits N H B) :=
  (taylor_height hx N).pair (taylor_denom N hd)

/-- Number of distinct points for an s-dimensional order-N calculation. -/
def visits (s N : ℕ) := (2*N+1)^s

def gridDen (s N d : ℕ) := weightDen (2*N)^s * taylorDen N d

def gridDenBits (s N H : ℕ) := weightDenBits (2*N)*s + taylorDenBits N H

def summandMagnitudeBits (s N B : ℕ) := rowBits (2*N) (2*N)*s + taylorMagnitudeBits N B

def gridMagnitudeBits (s N B : ℕ) := (2*N+1)*s + summandMagnitudeBits s N B

def gridBits (s N H B : ℕ) := gridDenBits s N H + gridMagnitudeBits s N B

theorem grid_denom (s N : ℕ) (hd : Denom d H) :
    Denom (gridDen s N d) (gridDenBits s N H) :=
  ((weight_denom (2*N)).pow s).mul (taylor_denom N hd)

variable {α : Type*} [Fintype α] {f : (α → ℚ) → Pair} {r : ℚ}

theorem summand_height (v : α → Fin (2*N+1))
    (hx : Height d B (embed (embedPair (scale r (f (point v)))))) :
    Height (gridDen (Fintype.card α) N d) (summandMagnitudeBits (Fintype.card α) N B)
      (embed (embedPair (summand r N f v))) := by
  rw [summand, scale_formula]
  exact (tensor_weight_height v).mul (taylor_height hx N)

theorem summand_size (v : α → Fin (2*N+1)) (hd : Denom d H)
    (hx : Height d B (embed (embedPair (scale r (f (point v)))))) :
    PairBits (summand r N f v) (gridBits (Fintype.card α) N H B) :=
  ((summand_height v hx).pair (grid_denom _ _ hd)).mono
    (Nat.add_le_add_left (Nat.le_add_left _ _) _)

variable [DecidableEq α]

theorem card_grid (α : Type*) [Fintype α] [DecidableEq α] (N : ℕ) :
    Fintype.card (α → Fin (2*N+1)) = visits (Fintype.card α) N := by
  rw [visits, Fintype.card_fun, Fintype.card_fin]

theorem visits_eval (s P : ℕ) : visits s (2^22*P) = (2^23*P+1)^s := by
  rw [visits, ← Nat.mul_assoc]
  rfl

theorem partial_grid_height (s : Finset (α → Fin (2*N+1)))
    (hx : ∀ v : α → Fin (2*N+1), Height d B (embed (embedPair (scale r (f (point v)))))) :
    Height (gridDen (Fintype.card α) N d) (gridMagnitudeBits (Fintype.card α) N B)
      (embed (embedPair (∑ v ∈ s, summand r N f v))) := by
  have hc : s.card ≤ 2^((2*N+1)*Fintype.card α) := by
    apply s.card_le_univ.trans
    rw [card_grid, visits, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  rw [map_sum, map_sum]
  exact Height.sum s hc (fun v _ => summand_height v (hx v))

theorem partial_grid_size (s : Finset (α → Fin (2*N+1))) (hd : Denom d H)
    (hx : ∀ v : α → Fin (2*N+1), Height d B (embed (embedPair (scale r (f (point v)))))) :
    PairBits (∑ v ∈ s, summand r N f v) (gridBits (Fintype.card α) N H B) :=
  (partial_grid_height s hx).pair (grid_denom _ _ hd)

theorem evalAt_size (hd : Denom d H) (hx : ∀ v : α → Fin (2*N+1),
    Height d B (embed (embedPair (scale r (f (point v)))))) :
    PairBits (evalAt r N f) (gridBits (Fintype.card α) N H B) :=
  partial_grid_size univ hd hx

def exponentDen (P d : ℕ) :=
  (ThetaPoisson.piApprox P).den * sampleDen (2*(2^22*P)) d

def exponentDenBits (P H : ℕ) :=
  6*(25*P+3)^2+2 + sampleDenBits (2*(2^22*P)) H

def exponentMagnitudeBits (P : ℕ) := 2+(15+P)

/-- Exponent for each reduced numerator and denominator of the result. -/
def evalBits (s P H : ℕ) :=
  gridBits s (2^22*P) (exponentDenBits P H) (exponentMagnitudeBits P)

theorem exponent_denom (P : ℕ) (hd : Denom d H) :
    Denom (exponentDen P d) (exponentDenBits P H) :=
  (Denom.pi P).mul (sample_denom _ hd)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : ThetaPoisson.Input ι → ℂ} {g : (ι × Bool → ℚ) → Pair}

theorem exponent_height
    (hf : ∀ x, embed (embedPair (g x)) = F (fun i => (x i : ℝ)))
    (hF : ThetaPoisson.GaussianQuadratic F) (hg : ∀ x, Sample x → ComplexGrid d (F x))
    (hb : ∀ x ∈ Set.Icc (0 : ThetaPoisson.Input ι) 1, ‖F x‖ ≤ 20000*(P : ℝ))
    (v : ι × Bool → Fin (2*(2^22*P)+1)) :
    Height (exponentDen P d) (exponentMagnitudeBits P)
      (embed (embedPair (scale (ThetaPoisson.piApprox P) (g (point v))))) := by
  rw [scale_formula]
  exact (Height.pi P).mul (sample_height hf hF hg hb v)

theorem eval_size
    (hf : ∀ x, embed (embedPair (g x)) = F (fun i => (x i : ℝ)))
    (hF : ThetaPoisson.GaussianQuadratic F) (hd : 0 < d) (hD : d ≤ 2^H)
    (hg : ∀ x, Sample x → ComplexGrid d (F x))
    (hb : ∀ x ∈ Set.Icc (0 : ThetaPoisson.Input ι) 1, ‖F x‖ ≤ 20000*(P : ℝ)) :
    PairBits (eval P g) (evalBits (Fintype.card (ι × Bool)) P H) :=
  evalAt_size (exponent_denom P ⟨hd,hD⟩) (exponent_height hf hF hg hb)

end ECSolve.Integral
