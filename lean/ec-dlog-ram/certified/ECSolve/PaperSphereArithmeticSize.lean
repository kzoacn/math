import ECSolve.PaperSphereWeight
namespace ECSolve.FineDigits.SphereGrid
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Newton.Formula Digits Signed Signed.Compress
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT
variable {m : ℕ} (T : CurveInput) (w : Word (input T).B (input T).d) (j : Edge.Step w)
    (r : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T))
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)
    (J : ℕ)


/-- Maximum loop data for a sampled grid. Include the full axis widths
and the precision of a frequency, never the product of the periods. -/
def scalarSize (m ℓ : ℕ) :=
  let a := LiftedSearch.width T
  let A := Sphere.A T
  let g := Sphere.depth T
  let V := Signed.radius A m (Sphere.top T)
  let l := allLevel A m
  (input T).d + a + m + g + ℓ + J + V + cutoff A m + Sphere.size T +
    gridPrecision A m V J (radix T) a (2*g) ℓ +
    precisionBits l V J (radix T) a (2*g) ℓ

theorem scalarSize_le (p : ℕ) : ∃ k, ∀ (T : CurveInput) {m J ℓ : ℕ}
    (w : Word (input T).B (input T).d) (_j : Edge.Step w),
    m ≤ 7*(input T).d → J ≤ Sphere.radius (radix T) (LiftedSearch.width T) →
    ℓ ≤ overhead p (bitSpan T.q) →
    scalarSize T J m ℓ ≤ overhead k (bitSpan T.q) := by
  obtain ⟨v,hv⟩ := gridInputs p
  obtain ⟨z,hz⟩ := precision_bound p
  have hu : Low (fun _ n => overhead v n) := ⟨v,fun _ _ _ => le_rfl⟩
  have hs : Low (fun _ n => ceilSqrt n) :=
    ⟨1,fun _ _ _ => by rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs.pow 2).mono fun _ _ _ => le_ceilSqrt_sq _
  obtain ⟨k,hk⟩ := ((((Low.const 4).mul hs).add ((Low.const 9).mul hu)).add (hn.pow z))
  refine ⟨k,?_⟩
  intro T m J ℓ w j hm hJ hℓ
  let l := allLevel (Sphere.A T) m
  obtain ⟨ha,hm',hg,hq,hB,hV,hc,_,_,_,hs'⟩ := hv T l w j hm hJ hℓ
  have hp := hz T l w j hm hJ hℓ
  have hh : J ≤ Sphere.size T := by unfold Sphere.size Sphere.alphabet; omega
  have hd : (input T).d ≤ 4*ceilSqrt (bitSpan T.q) := dim_bound _
  unfold PolyAt at hp
  unfold l at hp
  refine le_trans ?_ (hk 0 _ (bitSpan_gt_one T.q))
  unfold scalarSize
  dsimp only
  omega

/-- Rational cell charge for the terminal phase and real exponential.
The sine/cosine series has P+33 terms, the pi series 25*(P+1)+3
terms, and the decay series 17*(P+1). Each term allows linear scans
for powers, factorials and signs. -/
def atomWork (p : ℕ) := 65536*(p+40)^3

/-- One period of one Fourier axis. Allow the amplification precision
guard, two decay factors, the phase and arithmetic on a complex pair. -/
def twistWork (u : ℕ) :=
  let p := u+(2+u)*(2*u+2)+u+5*u+5*u+2
  4*atomWork p+128

/-- Per frequency. The first term allows dense affine and quadratic
assembly, generator and discrete log search, row preparation and
indexing. The second term covers the Fourier coefficients. The last
charges the full root row, dyadic rounding and scalar decoding. -/
def frequencyWork (u : ℕ) :=
  65536*(u+2)^14 + (2*u+2)*(periodBound u)*(twistWork u+16) +
    (u+1)*(atomWork (u+2*u+4)+256*(u+1)^2)

theorem low_frequency {z : ℕ → ℕ → ℕ} (h : Low z) :
    Low (fun p q => frequencyWork (z p q)) := by
  have c := Low.const
  have ha : ∀ {f}, Low f → Low (fun p q => atomWork (f p q)) :=
    fun {_} hf => (c 65536).mul ((hf.add (c 40)).pow 3)
  have x := ((c 2).mul h).add (c 2)
  have y := h.add (c 1)
  have f := (c 5).mul h
  have p := ((((h.add (((c 2).add h).mul x)).add h).add f).add f).add (c 2)
  have tw := ((c 4).mul (ha p)).add (c 128)
  have pe := ((c 8).mul x).mul y
  have roots := y.mul ((ha ((h.add ((c 2).mul h)).add (c 4))).add ((c 256).mul (y.pow 2)))
  exact (((c 65536).mul ((h.add (c 2)).pow 14)).add ((x.mul pe).mul (tw.add (c 16)))).add roots

end ECSolve.FineDigits.SphereGrid
