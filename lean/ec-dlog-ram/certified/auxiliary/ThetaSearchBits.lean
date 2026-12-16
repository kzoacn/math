import ThetaStates

/-!
# Polynomial input heights for the actual integer searches

`runs_with_states` chooses reductions and runs before choosing any
moment or enumeration data. For every subsequent `Data` using those
same runs, `SearchBits` includes the bound `IntData.inputBound` on
the reduced rational Gram matrix, the actual reference center and
the squared radius. The height exponent is the explicit polynomial
`searchBits`. The theorem retains the original search set, its two
visit counts, and `IntData.SmallBranches` for the cleared input with
this same exponent.

The hypotheses on the integral and rational phase coefficients are
packaged in `BoundedInput`. The bounds concern input magnitudes and
integer recursion operands. They do not provide a bit-operation count
for basis reduction or the independent modular moment calculation.
-/

noncomputable section
namespace BinaryEC.ThetaBox
open Matrix BinaryEC.Poisson BinaryEC.ThetaPoisson BinaryEC.Smoothing BinaryEC.Enumeration
open scoped BigOperators Real

variable {d I H S P n p B m r : ℕ}

lemma FractionBits.mono {q : ℚ} (h : FractionBits q I) (he : I ≤ H) :
    FractionBits q H :=
  ⟨h.1.trans (pow_le_pow_right₀ (by norm_num) he),h.2.trans (Nat.pow_le_pow_right (by decide) he)⟩

lemma Grid.fraction {x : ℝ} {q : ℚ} (h : Grid d x) (hd : 0 < d)
    (hD : d ≤ 2^H) (hx : |x| ≤ (2:ℝ)^S) (he : (q:ℝ) = x) :
    FractionBits q (H+S) := by
  obtain ⟨z,hz⟩ := h
  have hd' : d ≤ 2^(H+S) := hD.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  apply fraction_bits (z:=z) hd hd' (by rw [he,hz])
  rw [← hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),pow_add]
  exact mul_le_mul (by exact_mod_cast hD) hx (abs_nonneg _) (by positivity)

lemma radius_fraction (h : Budget n p r B m P) :
    FractionBits (radiusCode n p r B m) (13+P) := by
  have he : (radiusCode n p r B m:ℝ) = (4900:ℝ)*P := by
    rw [radiusCode_cast,← h.value,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_num
  apply fraction_bits (d:=1) (z:=4900*(P:ℤ)) Nat.one_pos (one_le_pow₀ (by decide))
  · push_cast
    rw [he,one_mul]
  · push_cast
    rw [abs_of_nonneg (by positivity),pow_add]
    exact mul_le_mul (by norm_num) (Fits.nat P).2 (Nat.cast_nonneg _) (by positivity)

def searchBits (r P I : ℕ) :=
  periodBits r P I + (stateDenBits P I + stateBits r P I) + (13+P)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An integer search, including the verified height of the specific
rational data passed to it. -/
def SearchBits (T : Matrix ι ι ℂ) (q : State ι) (n p : ℕ) (B m : ℝ)
    (P : ℕ) (K : Finset (ι → ℤ)) (H : ℕ) : Prop :=
  let r := Fintype.card ι
  ∃ (e : Fin r ≃ ι) (V : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℚ),
    V.map (fun z => (z:ℝ)) = (imPart T).submatrix e e ∧
    (fun i => (c i:ℝ)) = q.a ∘ e ∧
    let M := radiusCode n p r B m
    let data := IntData.fromRationals V c M
    K = (data.search r).map (indexEquiv e).toEmbedding ∧
    K.card ≤ data.visits ∧
    (data.visits:ℝ) ≤ ((2:ℝ)^15)^r * (P:ℝ)^((r:ℝ)/2) ∧
    (data.visits:ℝ) < (2:ℝ)^((P:ℝ)/20) ∧
    IntData.inputBound V c M H ∧ data.SmallBranches (IntData.inputHeight r H)

omit [Fintype ι] [DecidableEq ι] in
lemma StateGrid.parameter_bits {q : State ι} (hg : StateGrid d q)
    (hb : StateBound ((2:ℝ)^S) q) (hd : 0 < d) (hD : d ≤ 2^H) :
    (∀ i, ∀ z : ℚ, (z:ℝ)=q.a i → FractionBits z (H+S)) ∧
    (∀ i, ∀ z : ℚ, (z:ℝ)=q.w i → FractionBits z (H+S)) ∧
    ∀ z : ℚ, (z:ℝ)=q.φ → FractionBits z (1+(H+H)+S*2) := by
  refine ⟨fun i _ he => (hg.center i).fraction hd hD (hb.center i) he,
    fun i _ he => (hg.frequency i).fraction hd hD (hb.frequency i) he,?_⟩
  intro z he
  have hD' : 2 * (d*d) ≤ 2^(1+(H+H)) := by
    rw [pow_add,pow_one,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hD hD)
  exact hg.phase.fraction (by positivity) hD' (by rw [pow_mul];exact hb.phase) he

omit [DecidableEq ι] in
theorem bounded_search {T : Matrix ι ι ℂ} {q : State ι} {K : Finset (ι → ℤ)}
    (hs : Search T q n p B m P K) (h : Budget n p (Fintype.card ι) B m P)
    (ht : Shared T (periodBits (Fintype.card ι) P I))
    (hg : StateGrid (stateDen P m d) q)
    (hb : StateBound ((2:ℝ)^(stateBits (Fintype.card ι) P I)) q)
    (hd : 0 < d) (hD : d ≤ 2^I) :
    SearchBits T q n p B m P K (searchBits (Fintype.card ι) P I) := by
  let r := Fintype.card ι
  let H := searchBits r P I
  obtain ⟨e,V,c,hV,hc,hk,hn,hcost,hvis,hbranch⟩ := hs
  have hp := hg.parameter_bits hb (stateDen_pos _ (by exact_mod_cast h.denom) hd)
    (stateDen_le h hD)
  have hi : IntData.inputBound V c (radiusCode n p r B m) H := by
    intro a
    change FractionBits (IntData.entry V c _ a) H
    rcases a with ⟨i,j⟩ | _ | i
    · have he : (V i j:ℝ) = (T (e i) (e j)).im :=
        congrArg (fun Y : Matrix (Fin r) (Fin r) ℝ => Y i j) hV
      exact (ht.imag _ _ he).mono ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · exact (radius_fraction h).mono (Nat.le_add_left _ _)
    · have he : (c i:ℝ) = q.a (e i) := congrFun hc i
      exact (hp.1 _ _ he).mono ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  exact ⟨e,V,c,hV,hc,hk,hn,hcost,hvis,hi,hbranch _ hi⟩

/-- The same bounded family is available for any later choice of finite
data compatible with its runs, including choices with extra coverage
properties. The height result uses no assumption on the selected cells
beyond the search certificate already carried by `Cell`. -/
theorem runs_with_states (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hB : 2 ≤ B) (hm : 1 ≤ m) (a : Axis ι → ℤ)
    (b : Axis ι → ℕ) (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i ≤ B)
    (A : Matrix (Axis ι) (Axis ι) ℤ) (hs : Aᵀ=A)
    (l : Axis ι → ℝ) (hx : BoundedInput A a l I d) :
    let r := Fintype.card (Axis ι)
    let P := precision n p r B m
    let Δ := spacing P r
    ∃ (D : ∀ c : Plan (depth P b), FinalBasis A m b c) (runs : ∀ c, Run (D c)),
      (∀ c, let F := D c
        Visit (initial A m b (codes c)) .framed F.k F.T F.M F.N ∧
        F.k ≤ 4*P ∧
        MatrixData F.T F.M F.N (operandBits r P I) (columnBits r P I) (scaleBits r P) (4*P)) ∧
      (∀ c v, v ∈ rectangles P c → ∀ x, Sample x →
        StateGrid (stateDen P m d) ((runs c).states a l Δ v x) ∧
        StateBound ((2:ℝ)^(stateBits r P I)) ((runs c).states a l Δ v x)) ∧
      (∀ w : Data n p P B a l D, w.run = runs →
        ∀ c v, SearchBits (D c).T ((w.run c).states a l Δ v.1 0)
          n p B m P (w.cell c v).sites (searchBits r P I)) := by
  intro r P Δ
  have h := precision_spec hn hp (Fintype.card_pos (α:=Axis ι)) hB hm
  obtain ⟨D,runs,hD,hstates⟩ := runs_with_samples h hs hb hb' hx
  refine ⟨D,runs,hD,hstates,?_⟩
  intro w hw c v
  obtain ⟨hg,hsb⟩ := hstates c v.1 v.2 0 Sample.zero
  rw [← hw] at hg hsb
  exact bounded_search (w.cell c v).search h (hD c).2.2.shared hg hsb hx.denom_pos hx.denom_size

end BinaryEC.ThetaBox
