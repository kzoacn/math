import ECSolve.PaperSphereCallsVisits
noncomputable section
namespace ECSolve.FineDigits.SphereGrid
open Gaussian.Gram Gaussian.Gram.RatForm ShortBox.Window
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Newton.Formula Digits Signed Signed.Compress
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT
open scoped Classical

def setupWork {l d N : ℕ} (_S : Squares l N) (_Q : Quad l) (_F : Row l d)
    (w : Fin d → Windows.Interval) (M t : ℕ) :=
  Window.executeWork l N w M t

section
variable {m : ℕ}
variable (T : CurveInput) (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T))
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level (Sphere.A T) m) (σ : Fin (Edge.quotientCount w j.val) → Bool)
    (c : Coset m (2*Sphere.depth T)) (lo hi J : ℕ) {ℓ : ℕ} [Fact ℓ.Prime]
    (b : SlotsFor (LiftedSearch.width T) m (Sphere.depth T) → ZMod ℓ)

def sharedWindowWork :=
  if hlt : lo < hi then
    if ∀ i, b i ≠ 0 then
      let a := LiftedSearch.width T
      let A := Sphere.A T
      let M := Sphere.truncation T
      let V := Signed.radius A m (Sphere.top T)
      let g := Sphere.depth T
      let z := scales (Grid.reduced l ℓ) V J (2*g)
      let s := gridPrecision A m V J (radix T) a (2*g) ℓ
      let F := Signed.Compress.forms w j r L σ c a A M
      let Q := Signed.Compress.phase (Signed.Compress.limit (Sphere.size T) A m (Sphere.top T))
        (RAM.addresses a (Newton.Formula.axes a m (2*g))) b
      let x := request T w j l J ℓ hlt
      ∑ h : Fin (ℓ-1), ∑ i : Damping.Frequency z,
        setupWork (rowSquares z (SphereGrid.rows a (radix T) c) s)
          ((Q.scale ((h.val:ℚ)/(ℓ-1:ℕ))).add (rowPhase z (SphereGrid.rows a (radix T) c) i))
          (augmentRow (radix T) F) x.1 x.2.1 x.2.2
    else 0
  else 0

theorem shared_window_le (p : ℕ) : ∃ v, ∀ (T : CurveInput)
    (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (l : Level (Sphere.A T) m) (σ : Fin (Edge.quotientCount w j.val) → Bool)
    (c : Coset m (2*Sphere.depth T)) {lo hi J ℓ : ℕ} [Fact ℓ.Prime]
    (b : SlotsFor (LiftedSearch.width T) m (Sphere.depth T) → ZMod ℓ),
    2 < bitSpan T.q → hi ≤ 2^bitSpan T.q →
    J ≤ Sphere.radius (radix T) (LiftedSearch.width T) → ℓ ≤ overhead p (bitSpan T.q) →
    sharedWindowWork T w j r L l σ c lo hi J b ≤
      sharedCalls w j l (Sphere.truncation T) (Sphere.top T) (radix T) lo hi J b *
      overhead v (bitSpan T.q) := by
  obtain ⟨u,hu⟩ := raw_limit p
  obtain ⟨t,s,k,hk⟩ := fits p
  obtain ⟨v,hv⟩ := executeWork_le u (k+(189+240*s))
  refine ⟨v,?_⟩
  intro T w j r m L l σ c lo hi J ℓ _ b hn hh hJ hℓ
  have ho := (Edge.counts j.isLt).1
  have hq := (Edge.counts j.isLt).2.1
  have hdim := Signed.dimension r L
  have hm : m ≤ 7*(input T).d := by omega
  unfold sharedWindowWork sharedCalls
  split
  next hlt =>
    split
    · simp only [decodeCalls,sum_mul]
      refine sum_le_sum fun h _ => sum_le_sum fun i _ => ?_
      have hf := hk T l w j hn hm hJ hℓ ((Nat.sub_le hi lo).trans hh) hlt
      have hr := request_rank T w j l J hlt hm hf
      have hl := hu T w j r L l σ c b hJ hℓ hn hh hlt h h.isLt i
      exact hv _ _ _ _ (bitSpan_gt_one T.q)
        (Nat.succ_le_succ hq) (hf.2.2.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
        (hr.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) hl
    · exact Nat.zero_le _
  · exact Nat.zero_le _
end
variable {m : ℕ} (T : CurveInput) (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T))
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (lo hi J : ℕ)

/-- Include every coset, even those omitted by the admissibility filter. -/
def rowWindowWork (b : Bases T m) (ℓ : ℕ) :=
  if h : ℓ.Prime then
    letI : Fact ℓ.Prime := ⟨h⟩
    ∑ v : Fin (ℓ-1), ∑ c : Coset m (2*Sphere.depth T), ∑ σ ∈ choices w j r,
      sharedWindowWork T w j r L (allLevel (Sphere.A T) m) σ c lo hi J
        (b c ℓ ((v.val+1:ℕ) : ZMod ℓ))
  else 0

def nodeWindowWork (b : Bases T m) :=
  ∑ ℓ ∈ SphereCRT.primes (oddInput T).presentation w j r L (Sphere.A T) (radix T)
    (LiftedSearch.width T) (Sphere.top T), rowWindowWork T w j r L lo hi J b ℓ

theorem node_window_budget : ∃ c u, ∀ (T : CurveInput)
    (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) {m : ℕ}
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    {lo hi J : ℕ} (b : Bases T m),
    2 < bitSpan T.q → hi ≤ 2^bitSpan T.q →
    J ≤ Sphere.radius (radix T) (LiftedSearch.width T) →
    let n := bitSpan T.q
    (Sphere.degree T+1) * nodeWindowWork T w j r L lo hi J b ≤
      overhead c n * Sphere.Y n^6 * PaperRate.windows u (PaperRate.dimension n) n := by
  obtain ⟨p,hp⟩ := SphereCRT.fits
  obtain ⟨v,hv⟩ := shared_window_le p
  obtain ⟨c,u,hc⟩ := node_budget
  refine ⟨c+v,u,?_⟩
  intro T w j r m L lo hi J b hn hh hJ n
  have hb := hc T w j r L b hn ((Nat.sub_le hi lo).trans hh) hJ
  have he : nodeWindowWork T w j r L lo hi J b ≤ nodeCalls T w j r L lo hi J b * overhead v n := by
    unfold nodeWindowWork nodeCalls
    rw [sum_mul]
    refine sum_le_sum fun ℓ hℓ => ?_
    unfold rowWindowWork rowCalls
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
