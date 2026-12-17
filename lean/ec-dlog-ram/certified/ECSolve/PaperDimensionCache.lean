import ECSolve.PaperSignedPrimeNode

/-! Share the integer Fourier coefficients across all interpolation samples
at one prime. Each phase response is used once per frequency per sample. -/
namespace ECSolve.ShortBox.Lifted.Signed
open ECIdentity Reassembly Scalar Finset
variable {σ I K : Type} [Field K] {A d L ℓ : ℕ}

def weight (g : ZMod ℓ) (roots : ℕ → ℕ → ℤ × ℤ) (h : ℕ) : ℤ × ℤ :=
  ∑ j ∈ range (ℓ-1), Fourier.representatives g j • roots h j

def weights (g : ZMod ℓ) (roots : ℕ → ℕ → ℤ × ℤ) :=
  Array.ofFn fun h : Fin (ℓ-1) => weight g roots h

def fastDecode (c : Array (ℤ × ℤ)) (phase : ℕ → ℤ × ℤ) (r s : ℕ) : ZMod ℓ :=
  let m := Responses.denominator ℓ r s
  let z := ∑ h ∈ range (ℓ-1), realProduct 1 (c[h]?.getD (0,0)) (phase h)
  ((2 * z + m) / ((2*m : ℕ) : ℤ) : ℤ)

theorem fastDecode_eq (g : ZMod ℓ) (T : Responses) (r s : ℕ) :
    fastDecode (weights g T.roots) T.phase r s = T.decode g r s := by
  have he : (∑ h ∈ range (ℓ-1), realProduct 1
      ((weights g T.roots)[h]?.getD (0,0)) (T.phase h)) = T.numerator g := by
    refine sum_congr rfl fun h hh => ?_
    have hh' := mem_range.mp hh
    simp [weights,hh',weight,realProduct,
      Prod.fst_sum,Prod.snd_sum,sum_mul,← sum_sub_distrib,mul_sub,mul_assoc]
  simp only [fastDecode,he,Responses.decode]

variable (E : Encoding K) (B : Domain σ d)
  (b : I → K) (q : (σ → ℤ) → I → ℤ) (J : I → ℕ)
  (u : (σ → ℤ) → ℤ) (P : Plan A (σ → ℤ))
  [Fintype σ] [DecidableEq σ] [Fintype I]

def cached (run : Solver) (w ℓ : ℕ) : ZMod ℓ → ZMod ℓ :=
  let c := weights (generator ℓ) (fun h j => run (negative ℓ h j) (rootBits ℓ w d))
  fun t =>
    let a := auxBase E b t
    if ∀ i, a i ≠ 0 then
      let f := ExactNode.combined (Domain.logs a) (auxPower q J u)
      (factor P : ZMod ℓ) * fastDecode c
        (fun h => run (B.positive f ℓ h) (phaseBits ℓ w d))
        (rootBits ℓ w d + 2) (phaseBits ℓ w d + 2)
    else 0

omit [Fintype σ] [DecidableEq σ] in
theorem cached_eq (run : Solver) (w ℓ : ℕ) :
    cached E B b q J u P run w ℓ = node E B b q J u P run w (ℓ := ℓ) := by
  funext t
  unfold cached node Domain.primeNode
  dsimp only
  split
  · exact congrArg ((factor P : ZMod ℓ) * ·)
      (fastDecode_eq (generator ℓ) (B.query _ ℓ w run) _ _)
  · simp

theorem cached_rectangle [CharP K E.p] {run : Solver} (hv : Valid run)
    (hb : ∀ i, b i ≠ 0)
    (hp : ∀ i, B.Quadratic (fun x => q x i)) (hu : B.Quadratic u)
    (hn : ∀ x ∈ B.box, 0 ≤ u x)
    (hq : ∀ x ∈ B.box, ∀ i, |q x i| < (J i:ℤ))
    (hw : ∀ i, B.len i ≤ L) :
    runScan E B.box univ J P b (cached E B b q J u P run L) =
      ∑ x ∈ B.box, (-1:K)^(u x).toNat * ∏ i, b i ^ q x i := by
  rw [show cached E B b q J u P run L = _ from
    funext (cached_eq E B b q J u P run L)]
  exact rectangle_correct E B b q J u P hv hb hp hu hn hq hw

end ECSolve.ShortBox.Lifted.Signed
