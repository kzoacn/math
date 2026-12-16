import ECSolve.PaperGaussianEval
import ECSolve.PaperGaussianLeaf

/-! Aggregate rational parity terms with a guard bit for the leaf truncation.
Clamping the zero-frequency mass enforces the lower bound for division. -/
namespace ECSolve.Gaussian.Eval
open BinaryEC.Duplication Finset Voronoi.Metric
variable {r : ℕ}

def start (v : Bits r → Entry) : Entry :=
  ⟨max 1 (∑ i, (v i).mass), ∑ i, (v i).re, ∑ i, (v i).im⟩

theorem start_pos (v : Bits r → Entry) : 1 ≤ (start v).mass := le_max_left _ _

noncomputable def total (x : Bits r → Cell) : Cell :=
  ⟨∑ i, (x i).mass, ∑ i, (x i).phase⟩

theorem aggregate (x : Bits r → Cell) (v : Bits r → Entry) (a : Cell)
    (p : ℕ) (ha : 1 ≤ a.mass) (hx : Close (1/2^(p+1)) a (total x))
    (hv : ∀ i, Close (1/2^(p+1+r)) (x i) (view (v i))) :
    Close (1/2^p) a (view (start v)) := by
  have aux {E : Type} [NormedAddCommGroup E] (f g : Bits r → E)
      (h : ∀ i, ‖f i - g i‖ ≤ 1/(2:ℝ)^(p+1+r)) :
      ‖∑ i, f i - ∑ i, g i‖ ≤ 1/(2:ℝ)^(p+1) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h i).trans ?_)
    rw [sum_const,card_univ,show Fintype.card (Bits r) = 2^r by simp [Bits],
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add _ (p+1)]
    exact le_of_eq (by field_simp)
  have half : 1/(2:ℝ)^(p+1) + 1/2^(p+1) = 1/2^p := by rw [pow_succ]; ring
  constructor
  · have he := aux (fun i => (view (v i)).mass) (fun i => (x i).mass)
      (fun i => by rw [Real.norm_eq_abs]; exact (hv i).1)
    rw [Real.norm_eq_abs] at he
    have ht := (abs_sub_le (∑ i, (view (v i)).mass) (total x).mass a.mass).trans
      ((add_le_add he hx.1).trans_eq half)
    simp only [view,start,Rat.cast_max,Rat.cast_one,Rat.cast_sum]
    simp only [view] at ht
    rw [abs_le] at ht ⊢
    constructor
    · linarith [le_max_right (1:ℝ) (∑ i, ((v i).mass:ℝ))]
    · rw [sub_le_iff_le_add]
      exact max_le (by linarith [show 0 ≤ 1/(2:ℝ)^p by positivity]) (by linarith)
  · have he := aux (fun i => (view (v i)).phase) (fun i => (x i).phase)
      (fun i => (hv i).2)
    have hv' : (view (start v)).phase = ∑ i, (view (v i)).phase := by
      apply Complex.ext <;> simp [view,start,Complex.re_sum,Complex.im_sum]
    rw [hv']
    exact (norm_sub_le_norm_sub_add_norm_sub _ (total x).phase _).trans ((add_le_add he hx.2).trans_eq half)

noncomputable def terms (g : Voronoi.Metric r) (f : ShortBox.Vec r →+ ℤ)
    (σ : Period r) (a w : Vec r) (i : Bits r) : Cell :=
  let z := coset i (anchors g f i)
  let b := g.nearest limit f
  ⟨(normalizedTerm σ a 0 b z).re,normalizedTerm σ a w b z⟩

theorem total_terms (g : Voronoi.Metric r) (f : ShortBox.Vec r →+ ℤ)
    (σ : Period r) (a w : Vec r) :
    total (terms g f σ a w) = initial g f σ a w := by
  simp [total,terms,initial,leaf,Complex.re_sum]

def depth (r b t u : ℕ) := b + extra r b (t+1) u

def precision (r u t J : ℕ) := t + (J+5)*loss r u

theorem start_accuracy {g : Voronoi.Metric r} {f : ShortBox.Vec r →+ ℤ}
    {τ : Period r} {a : Vec r} (h : Matches g f τ a) (hg : g.Reduced)
    (ht : PositiveImag τ) {b : ℕ} (hs : Separated (scale (2^b) τ))
    (w : Vec r) (t u : ℕ) (v : Bits r → Entry) :
    let J := depth r b t u
    let σ := scale (2^J) τ
    let p := precision r u t J
    let e := exactCell σ a w (g.nearest limit f)
    1 ≤ e.mass →
    (∀ i, Close (1/2^(p+1+r)) (terms g f σ a w i) (view (v i))) →
    Close (err r u t J 0) e (view (start v)) := by
  intro J σ p e he hv
  apply aggregate (terms g f σ a w) v e p he _ hv
  rw [total_terms]
  have hi := initial_dyadic h hg ht hs w (t+1) u
  have eq : p+1 = t+1+(J+5)*loss r u := by unfold p precision; omega
  rw [eq]
  exact hi

/-- The positive mass channel uses a purely imaginary period. -/
theorem mass_lower {σ : Period r} (ht : PositiveImag σ)
    (hσ : ∀ i j, (σ i j).re = 0) (a : Vec r) (p : BinaryEC.Duplication.Lattice r) :
    1 ≤ (T σ a 0 p).re := by
  have hz (v : Vec r) : (q σ v).re = 0 := by
    simp [BinaryEC.Duplication.q,Complex.re_sum,hσ]
  have he (x : BinaryEC.Duplication.Lattice r) :
      (normalizedTerm σ a 0 p x).re = ‖normalizedTerm σ a 0 p x‖ := by
    rw [normalized_norm]
    simp [normalizedTerm,term,dot,wave,base,Complex.exp_im,Complex.exp_re,hz,sqdist_eq,← Real.exp_add]
    ring_nf
  have hs := (normalized_abs ht a 0 p).of_norm
  rw [normalized_sum,Complex.re_tsum hs]
  refine le_trans ?_ ((Complex.hasSum_re hs.hasSum).summable.le_tsum p fun x _ => ?_)
  · rw [he,normalized_norm]
    simp
  · rw [he]
    exact norm_nonneg _

theorem imaginary_start {g : Voronoi.Metric r} {f : ShortBox.Vec r →+ ℤ}
    {τ : Period r} {a : Vec r} (h : Matches g f τ a) (hg : g.Reduced)
    (ht : PositiveImag τ) (hz : ∀ i j, (τ i j).re = 0)
    {b : ℕ} (hs : Separated (scale (2^b) τ))
    (w : Vec r) (t u : ℕ) (v : Bits r → Entry) :
    let J := depth r b t u
    let σ := scale (2^J) τ
    let p := precision r u t J
    (∀ i, Close (1/2^(p+1+r)) (terms g f σ a w i) (view (v i))) →
    Close (1/2^p) (exactCell σ a w (g.nearest limit f)) (view (start v)) := by
  intro J σ p hv
  refine start_accuracy h hg ht hs w t u v ?_ hv
  have ht' : PositiveImag σ := by
    simpa [σ] using ht.scaled (by positivity : (0:ℝ) < 2^J)
  apply mass_lower ht'
  intro i j
  simp [σ,scale,hz]
  left
  norm_cast

end ECSolve.Gaussian.Eval
