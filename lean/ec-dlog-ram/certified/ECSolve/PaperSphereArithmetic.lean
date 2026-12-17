import ECSolve.PaperSphereArithmeticShared
namespace ECSolve.FineDigits.SphereGrid
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Newton.Formula Digits Signed Signed.Compress
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT
variable {m : ℕ} (T : CurveInput) (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T))
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (J : ℕ)


/-- The extra signed slot pays the parity and nonzero-base tests,
per-coset setup and the accumulation of the signed sum. -/
def nodeArithmetic :=
  ∑ ℓ ∈ SphereCRT.primes (oddInput T).presentation w j r L (Sphere.A T) (radix T)
      (LiftedSearch.width T) (Sphere.top T),
    (ℓ-1) * (Fintype.card (Coset m (2*Sphere.depth T)) *
      (((choices w j r).card+1) * sharedArithmetic T J m ℓ))

theorem node_arithmetic : ∃ k, ∀ (T : CurveInput)
    (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    {J : ℕ}, J ≤ Sphere.radius (radix T) (LiftedSearch.width T) →
    let n := bitSpan T.q
    (Sphere.degree T+1) * nodeArithmetic T w j r L J ≤ overhead k n * Sphere.Y n^6 := by
  obtain ⟨a,ha⟩ := SphereCRT.fits
  obtain ⟨c,hc⟩ := shared_arithmetic a
  obtain ⟨v,hv⟩ := SphereCRT.phase_count
  refine ⟨v+168+5+c,?_⟩
  intro T w j r m L J hJ n
  have hd : (input T).d ≤ 4*ceilSqrt n := dim_bound _
  have ho := (Edge.counts j.isLt).1
  have hq := (Edge.counts j.isLt).2.1
  have hdim := Signed.dimension r L
  have hm : m ≤ 7*(input T).d := by omega
  have hco := coset_budget j r L hd (Sphere.depth_bound T)
  have hch : (choices w j r).card+1 ≤ overhead 5 n := by
    have hs : (choices w j r).card ≤ overhead 4 n := by
      refine (card_le_univ _).trans ?_
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,overhead,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hx : 2 ≤ 2^ceilSqrt n := Nat.one_lt_two_pow (small_pos (bitSpan_gt_one T.q)).ne'
    unfold overhead at hs ⊢
    rw [pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_left _ hx)
    have := Nat.one_le_pow 4 (2^ceilSqrt n) (by positivity)
    omega
  let X := overhead 168 n * overhead 5 n * overhead c n * Sphere.Y n^4
  let S := SphereCRT.primes (oddInput T).presentation w j r L (Sphere.A T) (radix T)
    (LiftedSearch.width T) (Sphere.top T)
  have hrow (ℓ) (hℓ : ℓ ∈ S) :
      (ℓ-1) * (Fintype.card (Coset m (2*Sphere.depth T)) *
        (((choices w j r).card+1) * sharedArithmetic T J m ℓ)) ≤ ℓ*(ℓ-1)*X := by
    have h := hc T w j hm hJ ((ha T w j r L).prime ℓ hℓ)
    refine (Nat.mul_le_mul (Nat.sub_le ℓ 1)
      (Nat.mul_le_mul hco (Nat.mul_le_mul hch h))).trans_eq ?_
    dsimp only [X,n]
    ring
  refine (Nat.mul_le_mul_left _ (sum_le_sum hrow)).trans ?_
  rw [← sum_mul,← mul_assoc]
  refine (Nat.mul_le_mul_right X (hv T w j r L)).trans_eq ?_
  dsimp only [X,n]
  unfold overhead
  simp only [pow_add]
  ring

end ECSolve.FineDigits.SphereGrid
