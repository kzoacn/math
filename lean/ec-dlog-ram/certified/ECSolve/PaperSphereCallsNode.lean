import ECSolve.PaperSphereCallsGrid
noncomputable section
namespace ECSolve.FineDigits.SphereGrid
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Newton.Formula Digits Signed Signed.Compress
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT
variable {m : ℕ} (T : CurveInput) (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T))
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (lo hi J : ℕ)

/-- Include every coset, even those omitted by the admissibility filter. -/
def rowCharge (b : Bases T m) (ℓ : ℕ) :=
  if h : ℓ.Prime then
    letI : Fact ℓ.Prime := ⟨h⟩
    ∑ v : Fin (ℓ-1), ∑ c : Coset m (2*Sphere.depth T), ∑ σ ∈ choices w j r,
      sharedCharge T w j r L (allLevel (Sphere.A T) m) σ c lo hi J
        (b c ℓ ((v.val+1:ℕ) : ZMod ℓ))
  else 0

def nodeCharge (b : Bases T m) :=
  ∑ ℓ ∈ SphereCRT.primes (oddInput T).presentation w j r L (Sphere.A T) (radix T)
    (LiftedSearch.width T) (Sphere.top T), rowCharge T w j r L lo hi J b ℓ

theorem node_charge_budget : ∃ c u, ∀ (T : CurveInput)
    (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    {lo hi J : ℕ} (b : Bases T m),
    2 < bitSpan T.q → hi ≤ 2^bitSpan T.q →
    J ≤ Sphere.radius (radix T) (LiftedSearch.width T) →
    let n := bitSpan T.q
    (Sphere.degree T+1) * nodeCharge T w j r L lo hi J b ≤
      overhead c n * Sphere.Y n^6 * PaperRate.windows u (PaperRate.dimension n) n := by
  obtain ⟨p,hp⟩ := SphereCRT.fits
  obtain ⟨v,hv⟩ := shared_charge_le p
  obtain ⟨c,u,hc⟩ := node_budget
  refine ⟨c+v,u,?_⟩
  intro T w j r m L lo hi J b hn hh hJ n
  have hb := hc T w j r L b hn ((Nat.sub_le hi lo).trans hh) hJ
  have he : nodeCharge T w j r L lo hi J b ≤ nodeCalls T w j r L lo hi J b * overhead v n := by
    unfold nodeCharge nodeCalls
    rw [sum_mul]
    refine sum_le_sum fun ℓ hℓ => ?_
    unfold rowCharge rowCalls
    split
    next h =>
      let : Fact ℓ.Prime := ⟨h⟩
      simp only [sum_mul]
      refine sum_le_sum fun i _ => sum_le_sum fun c _ => sum_le_sum fun σ _ => ?_
      exact hv T w j r L _ σ c _ hn hh hJ ((hp T w j r L).prime ℓ hℓ)
    · exact Nat.zero_le _
  refine (Nat.mul_le_mul_left _ he).trans ?_
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ hb).trans_eq ?_
  dsimp only [n]
  unfold overhead
  rw [pow_add]
  ring
end ECSolve.FineDigits.SphereGrid
