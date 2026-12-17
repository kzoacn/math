import ECSolve.PaperDimensionCache
import ECSolve.PaperBranchCost

namespace ECSolve.ShortBox.Lifted.Signed
open ECIdentity Reassembly Scalar Finset
variable {σ I K : Type} [Field K] {A d L ℓ : ℕ}
variable (E : Encoding K) (B : Domain σ d)
  (b : I → K) (q : (σ → ℤ) → I → ℤ) (J : I → ℕ)
  (u : (σ → ℤ) → ℤ) (P : Plan A (σ → ℤ))
  [Fintype σ] [DecidableEq σ] [Fintype I]

abbrev Charge := ∀ {m : ℕ}, Phase m → ℕ → ℕ

/-- Charge the table once and the positive phases at every sample,
including an upper allowance for samples with a zero base. -/
def phaseWork (cost : Charge) (w ℓ : ℕ) :=
  (∑ h ∈ range (ℓ-1), ∑ j ∈ range (ℓ-1),
    cost (negative ℓ h j) (rootBits ℓ w d)) +
  ∑ t ∈ range ℓ, ∑ h ∈ range (ℓ-1),
    cost (B.positive (ExactNode.combined (Domain.logs (auxBase E b (t : ZMod ℓ)))
      (auxPower q J u)) ℓ h) (phaseBits ℓ w d)

noncomputable def phaseScan (cost : Charge) (w : ℕ) :=
  ∑ ℓ ∈ scan E B.box univ J P, phaseWork E B b q J u cost w ℓ

theorem phaseScan_le (cost : Charge) {N W : ℕ}
    (hN : PrimeSupply.limit (budget E B.box univ J P) ≤ N)
    (hr : ∀ ℓ ≤ N, ∀ p : Phase 0, p.Reduced → p.m = ℓ-1 →
      cost p (rootBits ℓ L d) ≤ W)
    (hp : ∀ ℓ ≤ N, ∀ p : Phase d, p.Reduced → p.m = 2*(ℓ-1) →
      p.len = B.length → cost p (phaseBits ℓ L d) ≤ W) :
    phaseScan E B b q J u P cost L ≤ (N+1) * (2 * (N * (N * W))) := by
  refine le_trans (b := ∑ _ ∈ scan E B.box univ J P, 2 * (N * (N * W)))
    (sum_le_sum ?_) ?_
  · intro ℓ hℓ
    have hs := scan_spec E B.box univ J P hℓ
    have hl : ℓ ≤ N := le_trans hs.2.2.2 hN
    have h2 : 1 < ℓ := lt_trans (by decide) hs.2.1
    have aux (a : ℕ) (ha : a ≤ N) (f : ℕ → ℕ → ℕ) (hf : ∀ i j, f i j ≤ W) :
        (∑ i ∈ range a, ∑ j ∈ range (ℓ-1), f i j) ≤ N * (N * W) := by
      refine le_trans (b := ∑ _ ∈ range a, ∑ _ ∈ range (ℓ-1), W)
        (sum_le_sum fun i _ => sum_le_sum fun j _ => hf i j) ?_
      simp only [sum_const,card_range,smul_eq_mul]
      exact Nat.mul_le_mul ha (Nat.mul_le_mul_right _ (by omega))
    rw [two_mul]
    unfold phaseWork
    apply Nat.add_le_add
    · apply aux _ (by omega)
      exact fun i j => hr ℓ hl _ (negative_reduced h2 i j) rfl
    · apply aux _ hl
      exact fun i j => hp ℓ hl _ (B.positive_reduced _ h2 j) rfl rfl
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((scan_card E B.box univ J P).2.trans
      (Nat.succ_le_succ hN))

end ECSolve.ShortBox.Lifted.Signed

namespace ECSolve.PaperRate
open ShortBox ShortBox.Endpoint ShortBox.Lifted.Signed
open ECIdentity Reassembly Scalar Finset
variable {σ I K : Type} [Field K] {a D d e L : ℕ}
variable (E : Encoding K) (B : Domain σ D)
  (b : I → K) (q : (σ → ℤ) → I → ℤ) (J : I → ℕ)
  (u : (σ → ℤ) → ℤ) (R : ShortBox.Lifted.Plan a (σ → ℤ))
  [Fintype σ] [DecidableEq σ] [Fintype I]

/-- Cost of repeating a cached rectangle scan at the branch count. The
allowed phase cost includes a fixed power of the logarithmic window. -/
theorem cached_branch_budget {n s t k v : ℕ} (hl : 2 ≤ Nat.clog 2 n)
    (hd : d ≤ dimension n) (he : e+1 ≤ Nat.clog 2 n ^ s)
    (P : ShortBox.Plan ℂ (d+d) (2*width e)) (hs : Scheduled P)
    (M : Fin d → ℕ) (r l₀ l₁ A : ℕ)
    (hg : Fintype.card (Groups M) ≤ windows t (dimension n) n)
    (cost : Charge) {N W : ℕ}
    (hN : PrimeSupply.limit (ShortBox.Lifted.Signed.budget E B.box univ J R) ≤ N)
    (hw : (l₀+1)*((l₁+1)*((N+1)*(2*(N*(N*W))))) ≤ overhead k n)
    (hr : ∀ ℓ ≤ N, ∀ p : Phase 0, p.Reduced → p.m = ℓ-1 →
      cost p (rootBits ℓ L D) ≤ W * (Nat.clog 2 n ^ dimension n)^v)
    (hp : ∀ ℓ ≤ N, ∀ p : Phase D, p.Reduced → p.m = 2*(ℓ-1) →
      p.len = B.length → cost p (phaseBits ℓ L D) ≤ W * (Nat.clog 2 n ^ dimension n)^v) :
    queries P M r l₀ l₁ A * phaseScan E B b q J u R cost L ≤
      overhead k n * windows (t+81+8*s+v) (dimension n) n := by
  refine (Nat.mul_le_mul_left _ (phaseScan_le E B b q J u R cost hN hr hp)).trans ?_
  have h := branch_budget hl hd he P hs M r l₀ l₁ A hg _ hw
  unfold windows at h ⊢
  rw [pow_add _ (t+81+8*s) v]
  simpa only [mul_assoc] using Nat.mul_le_mul_right ((Nat.clog 2 n ^ dimension n)^v) h

end ECSolve.PaperRate
