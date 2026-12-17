import ECSolve.PaperSphereArithmeticSize
namespace ECSolve.FineDigits.SphereGrid
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Newton.Formula Digits Signed Signed.Compress
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT
variable {m : ℕ} (T : CurveInput) (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T))
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (J : ℕ)


theorem precision_cover (m ℓ : ℕ) :
    let A := Sphere.A T
    let V := Signed.radius A m (Sphere.top T)
    let l := allLevel A m
    let a := LiftedSearch.width T
    let g := 2*Sphere.depth T
    let r := Nat.clog 2 ℓ
    let z := scales (reduced l ℓ) V J g
    let s := gridPrecision A m V J (radix T) a g ℓ
    let M := precisionBits l V J (radix T) a g ℓ
    let u := scalarSize T J m ℓ
    Scalar.rootBits ℓ 1 (width A m V g r (radix T) a) ≤ u+2*u+4 ∧
    Damping.guardBits z s r M + r + 5*s + 5*s + 2 ≤ u+(2+u)*(2*u+2)+u+5*u+5*u+2 ∧
    ∀ i, (z i).period (g+2) ≤ periodBound u := by
  intro A V l a g r z s M u
  have h : (input T).d + a + m + Sphere.depth T + ℓ + J + V + cutoff A m + Sphere.size T +
      s + M = u := rfl
  have hp : targetBits A m V g r (radix T) a ℓ + 4 + Nat.clog 2 (Fintype.card (Damping.Frequency z)) +
      (bits A m V J g a + Damping.weightBits z s r) = M := rfl
  have hr : r ≤ ℓ := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hg : g ≤ 2*u := by unfold g; omega
  constructor
  · unfold targetBits at hp
    unfold Scalar.rootBits
    change _ + 2*r + _ ≤ _
    omega
  constructor
  · unfold Damping.guardBits
    gcongr <;> omega
  intro i
  have hw : (z i).width ≤ u+1 := by
    cases i using Fin.cases
    · change J+1 ≤ _; omega
    next i =>
      cases i using Fin.cases
      · change V+1 ≤ _; omega
      · change cutoff A m + 1 ≤ _; omega
  unfold Damping.Axis.period periodBound
  exact Nat.mul_le_mul (by gcongr; omega) hw

/-- An unconditional upper charge for one signed evaluation. Inactive
and empty cases consume the same allowance. -/
def sharedArithmetic (m ℓ : ℕ) :=
  let A := Sphere.A T
  let V := Signed.radius A m (Sphere.top T)
  (ℓ-1) * periods A m V J (2*Sphere.depth T) * frequencyWork (scalarSize T J m ℓ)

theorem shared_arithmetic (p : ℕ) : ∃ k, ∀ (T : CurveInput) {m J ℓ : ℕ}
    (w : Word (input T).B (input T).d) (_j : Edge.Step w),
    m ≤ 7*(input T).d → J ≤ Sphere.radius (radix T) (LiftedSearch.width T) →
    ℓ ≤ overhead p (bitSpan T.q) →
    let n := bitSpan T.q
    sharedArithmetic T J m ℓ ≤ (ℓ-1)*overhead k n*Sphere.Y n^4 := by
  obtain ⟨v,hv⟩ := scalarSize_le p
  obtain ⟨k,hk⟩ := low_frequency (z:=fun _ n => overhead v n) ⟨v,fun _ _ _ => le_rfl⟩
  obtain ⟨a,ha⟩ := periods_bound
  refine ⟨a+k,?_⟩
  intro T m J ℓ w j hm hJ hℓ n
  have hu : scalarSize T J m ℓ ≤ overhead v n := hv T w j hm hJ hℓ
  have hf : frequencyWork (scalarSize T J m ℓ) ≤ overhead k n := by
    refine le_trans ?_ (hk 0 n (bitSpan_gt_one _))
    unfold frequencyWork atomWork periodBound twistWork
    dsimp only
    unfold atomWork
    gcongr
  unfold sharedArithmetic
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ (ha T hm hJ)) hf).trans_eq ?_
  unfold overhead
  dsimp only [n]
  rw [pow_add]
  ring

end ECSolve.FineDigits.SphereGrid
