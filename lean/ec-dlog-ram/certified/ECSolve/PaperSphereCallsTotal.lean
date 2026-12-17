import ECSolve.PaperSphereCallsBudget
noncomputable section
namespace ECSolve.FineDigits.SphereGrid
open PaperRate PaperRate.LiftedSearch ECIdentity Digits Primary TraceCRT.BinaryPT
open ShortBox Lifted
variable (D : CurveInput) {m ℓ lo hi : ℕ}
    (w : Word (input D).B (input D).d) (j : Edge.Step w)
    (l : Level (Sphere.A D) m) (J : ℕ)

def request (ℓ : ℕ) (h : lo < hi) :=
  let V := Signed.radius (Sphere.A D) m (Sphere.top D)
  let W := Signed.Compress.windows (g:=Sphere.depth D) (m:=m)
    w j (Sphere.A D) (Sphere.truncation D) (Sphere.top D)
  (prepend lo hi h W,
    precisionBits l V J (radix D) (LiftedSearch.width D) (2*Sphere.depth D) ℓ,
    bits (Sphere.A D) m V J (2*Sphere.depth D) (LiftedSearch.width D))

def Fits (r s k ℓ : ℕ) (h : lo < hi) : Prop :=
  let n := bitSpan D.q
  let x := request D w j l J ℓ h
  let e := Damping.exponent x.1 x.2.1 x.2.2
  (Fintype.card (HalfGrid.Choices (Damping.scales x.1 x.2.1 x.2.2)) ≤
    overhead k n * windows (2*r) (dimension n) n) ∧
    e+1 ≤ Nat.clog 2 n ^ s ∧ e+1 ≤ k*ceilSqrt n

theorem request_rank {r s k : ℕ} (h : lo < hi) (hm : m ≤ 7*(input D).d)
    (hf : Fits D w j l J r s k ℓ h) :
    let x := request D w j l J ℓ h
    rank (LiftedSearch.width D) m (2*Sphere.depth D) (Edge.quotientCount w j.val+1)
      (Damping.exponent x.1 x.2.1 x.2.2) ≤ (189+240*s)*ceilSqrt (bitSpan D.q) :=
  rank_le (bitSpan_gt_one _) (Edge.counts j.isLt).2.1 hf.2.1
    (places_bound (bitSpan_gt_one _)) hm (Sphere.depth_bound D)

theorem sharedCalls_le (r s k : ℕ) : ∃ c, ∀ (D : CurveInput) {m ℓ lo hi J : ℕ} [Fact ℓ.Prime]
    (w : Word (input D).B (input D).d) (j : Edge.Step w)
    (l : Level (Sphere.A D) m)
    (b : Signed.Compress.SlotsFor (LiftedSearch.width D) m (Sphere.depth D) → ZMod ℓ),
    m ≤ 7*(input D).d → J ≤ Sphere.radius (radix D) (LiftedSearch.width D) →
    (∀ h : lo < hi, Fits D w j l J r s k ℓ h) →
    let n := bitSpan D.q
    sharedCalls w j l (Sphere.truncation D) (Sphere.top D) (radix D) lo hi J b ≤
      (ℓ-1)*overhead c n*Sphere.Y n^4*windows (2*r) (dimension n) n := by
  obtain ⟨i,hi⟩ := periods_bound
  refine ⟨i+(k+(502*k+515+240*s)),?_⟩
  intro D m ℓ lo u J _ w j l b hm hJ hf n
  unfold sharedCalls
  split
  next h =>
    split
    · rw [decodeCalls_eq]
      have hg := gaussian_le (bitSpan_gt_one D.q) (Nat.succ_le_succ (Edge.counts j.isLt).2.1)
        _ _ _ (hf h).1 (hf h).2.1 (hf h).2.2
      refine (Nat.mul_le_mul (Nat.mul_le_mul_left (ℓ-1) (hi D hm hJ)) hg).trans_eq ?_
      dsimp only [n]
      unfold overhead
      rw [pow_add]
      ring
    · exact Nat.zero_le _
  · exact Nat.zero_le _

end ECSolve.FineDigits.SphereGrid
