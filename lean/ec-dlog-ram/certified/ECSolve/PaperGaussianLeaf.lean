import ECSolve.PaperGaussian
import ECSolve.PaperRounding

/-! Terminal data for the normalized Gaussian table. One reduced metric
and one covering list serve the original target and all parity translates. -/
noncomputable section
namespace ECSolve.Gaussian
open BinaryEC.Duplication
open Voronoi.Metric
variable {r : ℕ} (g : Voronoi.Metric r) (f : ShortBox.Vec r →+ ℤ)

def anchors (ν : Bits r) :=
  let L := cover limit g
  let t := g.score f (intBits ν)
  g.twice.query t L (levels t L)

theorem parity_cost (ν : Bits r) (x : BinaryEC.Duplication.Lattice r) :
    g.cost f (coset ν x) = g.cost f (intBits ν) +
      2*g.twice.cost (g.score f (intBits ν)) x := by
  have he : coset ν x = (x+x)+intBits ν := by funext i; simp [coset,two_mul]
  rw [he,cost,cost,cost,twice_q]
  simp only [Voronoi.Metric.q,score,map_add,AddMonoidHom.add_apply,AddMonoidHom.sub_apply]
  linarith [g.symm x (intBits ν)]

theorem anchors_min (hg : g.Reduced) (ν : Bits r) (x : BinaryEC.Duplication.Lattice r) :
    g.cost f (coset ν (anchors g f ν)) ≤ g.cost f (coset ν x) := by
  rw [parity_cost,parity_cost]
  have h := g.twice.solve (g.score f (intBits ν)) _
    (g.twice_covers (cover_correct limit g (g.ready_of_reduced hg))) x
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by decide))

/-- Squared distance in the integer coordinates after clearing
denominators, up to an additive constant independent of the vector. -/
def Matches (τ : Period r) (a : Vec r) :=
  ∃ c b : ℝ, 0 < c ∧ ∀ x, sqdist τ (embed x-a) = c*(g.cost f x:ℝ)+b

variable {g f} {τ : Period r} {a : Vec r}

theorem Matches.closest (h : Matches g f τ a) (hg : g.Reduced) :
    Nearest τ a (g.nearest limit f) ∧ ∀ ν, NearCoset τ a ν (anchors g f ν) := by
  obtain ⟨c,b,hc,he⟩ := h
  constructor
  · intro x
    rw [he,he]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (by exact_mod_cast g.nearest_reduced hg f x) hc.le) le_rfl
  · intro ν x
    rw [he,he]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (by exact_mod_cast anchors_min g f hg ν x) hc.le) le_rfl

theorem Matches.scaled (h : Matches g f τ a) {s : ℝ} (hs : 0 < s) :
    Matches g f (scale s τ) a := by
  obtain ⟨c,b,hc,he⟩ := h
  refine ⟨s*c,s*b,mul_pos hs hc,fun x => ?_⟩
  rw [sqdist_scale,he]
  ring

def initial (g : Voronoi.Metric r) (f : ShortBox.Vec r →+ ℤ)
    (τ : Period r) (a w : Vec r) : Cell :=
  ⟨(leaf τ a 0 (g.nearest limit f) (anchors g f)).re,
    leaf τ a w (g.nearest limit f) (anchors g f)⟩

def exactCell (τ : Period r) (a w : Vec r) (p : BinaryEC.Duplication.Lattice r) : Cell :=
  ⟨(T τ a 0 p).re,T τ a w p⟩

theorem initial_error (h : Matches g f τ a) (hg : g.Reduced)
    (ht : PositiveImag τ) (hs : Separated τ) (w : Vec r) {J t u : ℕ}
    (hj : t+(J+5)*loss r u+r+A₀ r+8 ≤ 2^J) :
    let σ := scale (((2^J:ℕ):ℝ):ℂ) τ
    Close (err r u t J 0) (exactCell σ a w (g.nearest limit f)) (initial g f σ a w) := by
  have hn := (h.scaled (by positivity : (0:ℝ) < ((2^J:ℕ):ℝ))).closest hg
  let σ := scale (((2^J:ℕ):ℝ):ℂ) τ
  have he (v : Vec r) : ‖leaf σ a v (g.nearest limit f) (anchors g f) -
      T σ a v (g.nearest limit f)‖ ≤ err r u t J 0 := by
    rw [norm_sub_rev]
    refine (terminal_error ht hs hj v hn.1 hn.2).trans ?_
    rw [zpow_neg,zpow_natCast,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by simp))
  refine ⟨?_,he w⟩
  exact (Complex.abs_re_le_norm _).trans (he 0)


/-- An explicit depth, allowing b initial doublings to clear small
squared lengths. -/
def extra (r b t u : ℕ) := t + (b+6)*loss r u + r + A₀ r + 12

theorem square_le {n : ℕ} (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith

theorem enough (r b t u : ℕ) :
    t+b*loss r u+(extra r b t u+5)*loss r u+r+A₀ r+8 ≤ 2^extra r b t u := by
  have h : loss r u + 1 ≤ extra r b t u := by unfold extra; nlinarith
  refine le_trans ?_ (square_le (by unfold extra; omega : 4 ≤ extra r b t u))
  have hh : t+b*loss r u+5*loss r u+r+A₀ r+8 ≤ extra r b t u := by
    unfold extra
    nlinarith
  nlinarith [Nat.mul_le_mul_left (extra r b t u) h]

theorem initial_dyadic (h : Matches g f τ a) (hg : g.Reduced)
    (ht : PositiveImag τ) {b : ℕ} (hs : Separated (scale (2^b) τ)) (w : Vec r) (t u : ℕ) :
    let J := b + extra r b t u
    let σ := scale (2^J) τ
    Close (err r u t J 0) (exactCell σ a w (g.nearest limit f)) (initial g f σ a w) := by
  have hp : (0:ℝ) < 2^b := by positivity
  have hm : Matches g f (scale (2^b) τ) a := by simpa using h.scaled hp
  have ht' : PositiveImag (scale (2^b) τ) := by simpa using ht.scaled hp
  have he := initial_error hm hg ht' hs w (enough r b t u)
  have eq : t+b*loss r u+(extra r b t u+5)*loss r u =
      t+(b+extra r b t u+5)*loss r u := by ring
  simpa only [scale_mul, Nat.cast_pow,Nat.cast_ofNat,Complex.ofReal_pow,Complex.ofReal_ofNat,
    ← pow_add,add_comm (extra r b t u) b,err,Nat.sub_zero,eq] using he

theorem table_bound (ht : PositiveImag τ) {b : ℕ} (hs : Separated (scale (2^b) τ))
    {p : BinaryEC.Duplication.Lattice r} (hp : Nearest τ a p) (w : Vec r) :
    ‖T τ a w p‖ ≤ U (r + (r*b + A₀ r)) := by
  have hb : PositiveImag (scale (2^b) τ) := by
    simpa using ht.scaled (by positivity : (0:ℝ) < 2^b)
  unfold U
  rw [pow_add,pow_add]
  exact (T_mass_bound ht w hp).trans (mul_le_mul_of_nonneg_left
    ((mass_iterate ht b).trans (mul_le_mul_of_nonneg_left (mass_bound hb hs) (by positivity)))
    (by positivity))

end ECSolve.Gaussian
