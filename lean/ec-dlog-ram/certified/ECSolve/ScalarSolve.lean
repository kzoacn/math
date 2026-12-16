import ECSolve.ScalarCRT

/-!
# Power sums in explicit finite fields

The signed reduction adds H + 1 to every exponent. Where the input
is known to be nonnegative, adding one suffices. In both cases the
strict shift makes every node with a zero base contribute zero.
-/

namespace ECSolve.Scalar

open Finset ECIdentity Reassembly

variable {σ β K : Type*} [Field K] {d J H L : ℕ}

def shift (J : ℕ) (p : β → (σ → ℤ) → ℤ) (i : β) (z : σ → ℤ) : ℤ :=
  p i z + J

variable [Fintype β]

theorem shift_sum {p : β → (σ → ℤ) → ℤ} {z : σ → ℤ}
    (he : ∑ i, (p i z).natAbs ≤ H) (J : ℕ) :
    ∑ i, (shift J p i z).toNat ≤ H + Fintype.card β * J := by
  calc
    _ ≤ ∑ i, ((p i z).natAbs + J) := sum_le_sum fun i _ => by unfold shift; omega
    _ ≤ _ := by rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]; omega

namespace Domain

variable (B : Domain σ d)

def shifted (run : Solver) (E : Encoding K) (J H L : ℕ) (b : β → K)
    (p : β → (σ → ℤ) → ℤ) : K :=
  B.ordinary run E (H + Fintype.card β * J) L b (shift J p) / ∏ i, b i^J

def signed (run : Solver) (E : Encoding K) (H L : ℕ) (b : β → K)
    (p : β → (σ → ℤ) → ℤ) : K :=
  B.shifted run E (H+1) H L b p

def node (run : Solver) (E : Encoding K) (H L : ℕ) (b : β → K)
    (p : β → (σ → ℤ) → ℤ) : K :=
  B.shifted run E 1 H L b p

variable [Fintype σ] [DecidableEq σ]

omit [Fintype β] in
theorem shift_quadratic {p : β → (σ → ℤ) → ℤ}
    (hp : ∀ i, B.Quadratic (p i)) (J : ℕ) (i : β) :
    B.Quadratic (shift J p i) := by
  obtain ⟨q,hq,he⟩ := hp i
  refine ⟨q + MvPolynomial.C (J : ℚ), (MvPolynomial.totalDegree_add _ _).trans
    (max_le hq (by rw [MvPolynomial.totalDegree_C]; decide)), ?_⟩
  intro z hz
  simp only [Joint.evalInt, map_add, MvPolynomial.eval_C, shift, Int.cast_add, Int.cast_natCast]
  exact congrArg (· + _) (he z hz)

theorem shifted_correct {run : Solver} (hv : Valid run) (E : Encoding K)
    {b : β → K} {p : β → (σ → ℤ) → ℤ}
    (hb : ∀ i, b i ≠ 0) (hp : ∀ i, B.Quadratic (p i))
    (hn : ∀ z ∈ B.box, ∀ i, 0 < shift J p i z)
    (he : ∀ z ∈ B.box, ∑ i, (p i z).natAbs ≤ H) (hw : ∀ i, B.len i ≤ L) :
    B.shifted run E J H L b p = ∑ z ∈ B.box, ∏ i, b i ^ p i z := by
  have hd : ∏ i, b i^J ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hb i)
  rw [shifted, B.ordinary_correct hv E b (B.shift_quadratic hp J) hn
    (fun z hz => shift_sum (he z hz) J) hw, div_eq_iff hd, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (hn z hz i).le, shift, zpow_add₀ (hb i), zpow_natCast]

theorem signed_correct {run : Solver} (hv : Valid run) (E : Encoding K)
    {b : β → K} {p : β → (σ → ℤ) → ℤ}
    (hb : ∀ i, b i ≠ 0) (hp : ∀ i, B.Quadratic (p i))
    (he : ∀ z ∈ B.box, ∑ i, (p i z).natAbs ≤ H) (hw : ∀ i, B.len i ≤ L) :
    B.signed run E H L b p = ∑ z ∈ B.box, ∏ i, b i ^ p i z := by
  apply B.shifted_correct hv E hb hp _ he hw
  intro z hz i
  have hi : (p i z).natAbs ≤ H :=
    (single_le_sum (f := fun j => (p j z).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (he z hz)
  unfold shift
  omega

theorem node_correct {run : Solver} (hv : Valid run) (E : Encoding K)
    {b : β → K} {p : β → (σ → ℤ) → ℤ}
    (hb : ∀ i, b i ≠ 0) (hp : ∀ i, Joint.Poly id 2 (p i))
    (hn : ∀ z ∈ B.box, ∀ i, 0 ≤ p i z)
    (he : ∀ z ∈ B.box, ∑ i, (p i z).toNat ≤ H) (hw : ∀ i, B.len i ≤ L) :
    B.node run E H L b p = Flatten.Node B.box b p := by
  have he' (z : σ → ℤ) (hz : z ∈ B.box) : ∑ i, (p i z).natAbs ≤ H := by
    refine (sum_le_sum (g := fun i => (p i z).toNat) fun i _ => ?_).trans (he z hz)
    have := hn z hz i
    change (p i z).natAbs ≤ (p i z).toNat
    omega
  have hn' (z : σ → ℤ) (hz : z ∈ B.box) (i : β) : 0 < shift 1 p i z := by
    have := hn z hz i
    unfold shift
    omega
  refine (B.shifted_correct hv E hb (fun i => B.of_poly (hp i)) hn' he' hw).trans ?_
  refine sum_congr rfl fun z hz => prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (hn z hz i)]

end Domain
end ECSolve.Scalar
