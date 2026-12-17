import ECSolve.GaussSolve
import ECSolve.PaperSignedPrime

/-! Compute signed auxiliary samples for a rectangular quadratic domain via
the repository's scalar phase solver. The sign has its own quadratic
exponent. A strictly positive shift makes a vanishing lifted base safe. -/
namespace ECSolve.ShortBox.Lifted.Signed
open ECIdentity Reassembly Scalar Finset
variable {σ I K : Type} [Field K] {A d L ℓ : ℕ}
variable (E : Encoding K) (B : Domain σ d)
  (b : I → K) (q : (σ → ℤ) → I → ℤ) (J : I → ℕ)
  (u : (σ → ℤ) → ℤ) (P : Plan A (σ → ℤ))

def auxBase (t : ZMod ℓ) : Option I → ZMod ℓ
  | none => -1
  | some i => digitValue E (b i) t

def auxPower : Option I → (σ → ℤ) → ℤ
  | none => fun x => u x + 2
  | some i => fun x => q x i + J i

variable [Fintype σ] [DecidableEq σ] [Fintype I]

theorem quad_add {g : (σ → ℤ) → ℤ} (hg : B.Quadratic g) (k : ℤ) :
    B.Quadratic (fun x => g x + k) := by
  obtain ⟨f,hd,hf⟩ := hg
  refine ⟨f + MvPolynomial.C (k:ℚ),
    (MvPolynomial.totalDegree_add _ _).trans (max_le hd (by rw [MvPolynomial.totalDegree_C]; decide)),?_⟩
  intro x hx
  simp only [Joint.evalInt,map_add,MvPolynomial.eval_C,Int.cast_add]
  exact congrArg (· + (k:ℚ)) (hf x hx)

def node (run : Solver) (w : ℕ) (t : ZMod ℓ) :=
  (factor P : ZMod ℓ) * B.primeNode run w (auxBase E b t) (auxPower q J u)

theorem node_correct [Fact ℓ.Prime] {run : Solver} (hv : Valid run)
    (hp : ∀ i, B.Quadratic (fun x => q x i)) (hu : B.Quadratic u)
    (hn : ∀ x ∈ B.box, 0 ≤ u x)
    (hq : ∀ x ∈ B.box, ∀ i, |q x i| < (J i:ℤ))
    (hw : ∀ i, B.len i ≤ L) (t : ZMod ℓ) :
    node E B b q J u P run L t =
      sample E B.box univ b q J (fun x => (-1)^(u x).toNat) P t := by
  have he : ∀ i, B.Quadratic (auxPower q J u i) := by
    rintro (_|i)
    · exact quad_add B hu _
    · exact quad_add B (hp i) _
  have hy : ∀ x ∈ B.box, ∀ i, 0 < auxPower q J u i x := by
    intro x hx i
    cases i with
    | none => have := hn x hx; simp only [auxPower]; omega
    | some i => have := (abs_lt.mp (hq x hx i)).1; simp only [auxPower]; omega
  rw [node,B.primeNode_correct hv _ he hy hw,Flatten.Node,mul_sum]
  refine sum_congr rfl fun x hx => congrArg ((factor P:ZMod ℓ) * ·) ?_
  rw [Fintype.prod_option]
  have hadd : (u x+2).toNat = (u x).toNat+2 := by have := hn x hx; omega
  simp only [auxBase,auxPower,hadd,pow_add,neg_sq,one_pow,mul_one,Int.cast_pow,
    Int.cast_neg,Int.cast_one,shifted]

theorem rectangle_correct [CharP K E.p] {run : Solver} (hv : Valid run)
    (hb : ∀ i, b i ≠ 0)
    (hp : ∀ i, B.Quadratic (fun x => q x i)) (hu : B.Quadratic u)
    (hn : ∀ x ∈ B.box, 0 ≤ u x)
    (hq : ∀ x ∈ B.box, ∀ i, |q x i| < (J i:ℤ))
    (hw : ∀ i, B.len i ≤ L) :
    runScan E B.box univ J P b (fun _ => node E B b q J u P run L) =
      ∑ x ∈ B.box, (-1:K)^(u x).toNat * ∏ i, b i ^ q x i := by
  have he := scan_correct E B.box univ J P b q (fun x => (-1)^(u x).toNat)
    (fun _ => node E B b q J u P run L) (fun i _ => hb i)
    (fun x hx i _ => (hq x hx i).le) (by simp [Int.natAbs_pow]) (by
      intro ℓ hℓ t
      have : Fact ℓ.Prime := ⟨(scan_spec E B.box univ J P hℓ).1⟩
      exact node_correct E B b q J u P hv hp hu hn hq hw t)
  simpa using he

/-- A concrete correctness instantiation. The existing Gaussian solver
has a dimension-dependent polynomial exponent. -/
theorem presented_rectangle (F : Primary.Presentation) (b : I → F.K)
    (hb : ∀ i, b i ≠ 0)
    (hp : ∀ i, B.Quadratic (fun x => q x i)) (hu : B.Quadratic u)
    (hn : ∀ x ∈ B.box, 0 ≤ u x)
    (hq : ∀ x ∈ B.box, ∀ i, |q x i| ≤ (J i:ℤ))
    (hw : ∀ i, B.len i ≤ L) :
    let E := Scalar.encoding F
    let J' := fun i => J i + 1
    runScan E B.box univ J' P b (fun _ => node E B b q J' u P Gauss.solve L) =
      ∑ x ∈ B.box, (-1:F.K)^(u x).toNat * ∏ i, b i ^ q x i := by
  have : CharP F.K (Scalar.encoding F).p := inferInstanceAs (CharP F.K F.p)
  apply rectangle_correct (Scalar.encoding F) B b q _ u P Gauss.valid hb hp hu hn _ hw
  intro x hx i
  have := hq x hx i
  dsimp
  omega

end ECSolve.ShortBox.Lifted.Signed
