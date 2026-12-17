import ECSolve.PaperSphereCallsPrecision
import ECSolve.PaperSphereCRT
namespace ECSolve.FineDigits.SphereGrid
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Newton.Formula Digits Signed Signed.Compress
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT
variable {m : ℕ} (T : CurveInput) (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T))
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (lo hi J : ℕ)

abbrev Bases (T : CurveInput) (m : ℕ) :=
  Coset m (2*Sphere.depth T) → ∀ ℓ, ZMod ℓ →
    SlotsFor (LiftedSearch.width T) m (Sphere.depth T) → ZMod ℓ

/-- Include every coset, even those omitted by the admissibility filter. -/
def rowCalls (b : Bases T m) (ℓ : ℕ) :=
  if h : ℓ.Prime then
    letI : Fact ℓ.Prime := ⟨h⟩
    ∑ v : Fin (ℓ-1), ∑ c : Coset m (2*Sphere.depth T), ∑ _ ∈ choices w j r,
      sharedCalls w j (allLevel (Sphere.A T) m) (Sphere.truncation T) (Sphere.top T)
        (radix T) lo hi J (b c ℓ ((v.val+1:ℕ) : ZMod ℓ))
  else 0

def nodeCalls (b : Bases T m) :=
  ∑ ℓ ∈ SphereCRT.primes (oddInput T).presentation w j r L (Sphere.A T) (radix T)
    (LiftedSearch.width T) (Sphere.top T), rowCalls T w j r lo hi J b ℓ

theorem node_budget : ∃ c u, ∀ (T : CurveInput)
    (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    {lo hi J : ℕ} (b : Bases T m),
    2 < bitSpan T.q → hi-lo ≤ 2^bitSpan T.q →
    J ≤ Sphere.radius (radix T) (LiftedSearch.width T) →
    let n := bitSpan T.q
    (Sphere.degree T+1) * nodeCalls T w j r L lo hi J b ≤
      overhead c n * Sphere.Y n^6 * PaperRate.windows u (PaperRate.dimension n) n := by
  obtain ⟨a,ha⟩ := SphereCRT.fits
  obtain ⟨p,s,k,hk⟩ := fits a
  obtain ⟨c,hc⟩ := sharedCalls_le p s k
  obtain ⟨v,hv⟩ := SphereCRT.phase_count
  refine ⟨v+168+4+c,2*p,?_⟩
  intro T w j r m L lo hi J b hn hlen hJ n
  have hd : (input T).d ≤ 4*ceilSqrt n := dim_bound _
  have ho := (Edge.counts j.isLt).1
  have hq := (Edge.counts j.isLt).2.1
  have hdim := Signed.dimension r L
  have hm : m ≤ 7*(input T).d := by omega
  have hco := coset_budget j r L hd (Sphere.depth_bound T)
  have hch : (choices w j r).card ≤ overhead 4 n := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,overhead,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let W := PaperRate.windows (2*p) (PaperRate.dimension n) n
  let X := overhead 168 n * overhead 4 n * overhead c n * Sphere.Y n^4 * W
  let S := SphereCRT.primes (oddInput T).presentation w j r L (Sphere.A T) (radix T)
    (LiftedSearch.width T) (Sphere.top T)
  have hrow (ℓ : ℕ) (hℓ : ℓ ∈ S) : rowCalls T w j r lo hi J b ℓ ≤ ℓ*(ℓ-1)*X := by
    have hp := (Scalar.primes_spec hℓ).1
    let : Fact ℓ.Prime := ⟨hp⟩
    have hf := hk T (allLevel (Sphere.A T) m) w j hn hm hJ ((ha T w j r L).prime ℓ hℓ) hlen
    have hcall := fun b' => hc T w j (allLevel (Sphere.A T) m) b' hm hJ hf
    rw [rowCalls,dite_eq_left hp]
    refine le_trans (sum_le_sum (fun i _ => sum_le_sum (fun d _ => sum_le_sum
      (fun _ _ => hcall (b d ℓ ((i.val+1:ℕ) : ZMod ℓ)))))) ?_
    simp only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
    refine (Nat.mul_le_mul (Nat.sub_le ℓ 1)
      (Nat.mul_le_mul hco (Nat.mul_le_mul_right _ hch))).trans_eq ?_
    dsimp only [X,W,n]
    ring
  refine (Nat.mul_le_mul_left _ (sum_le_sum hrow)).trans ?_
  rw [← sum_mul,← mul_assoc]
  refine (Nat.mul_le_mul_right X (hv T w j r L)).trans_eq ?_
  dsimp only [X,W,n]
  unfold overhead
  simp only [pow_add]
  ring

theorem node_rank : ∃ c, ∀ (T : CurveInput)
    (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    {lo hi J ℓ : ℕ} (h : lo < hi),
    2 < bitSpan T.q → hi-lo ≤ 2^bitSpan T.q →
    J ≤ Sphere.radius (radix T) (LiftedSearch.width T) →
    ℓ ∈ SphereCRT.primes (oddInput T).presentation w j r L (Sphere.A T) (radix T)
      (LiftedSearch.width T) (Sphere.top T) →
    let x := request T w j (allLevel (Sphere.A T) m) J ℓ h
    rank (LiftedSearch.width T) m (2*Sphere.depth T) (Edge.quotientCount w j.val+1)
      (Damping.exponent x.1 x.2.1 x.2.2) ≤ c*ceilSqrt (bitSpan T.q) := by
  obtain ⟨a,ha⟩ := SphereCRT.fits
  obtain ⟨p,s,k,hk⟩ := fits a
  refine ⟨189+240*s,?_⟩
  intro T w j r m L lo hi J ℓ h hn hlen hJ hℓ
  have ho := (Edge.counts j.isLt).1
  have hq := (Edge.counts j.isLt).2.1
  have hdim := Signed.dimension r L
  have hm : m ≤ 7*(input T).d := by omega
  exact request_rank T w j _ J h hm
    (hk T (allLevel (Sphere.A T) m) w j hn hm hJ ((ha T w j r L).prime ℓ hℓ) hlen h)
end ECSolve.FineDigits.SphereGrid
