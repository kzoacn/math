import ECSolve.PaperGuard
import ECIdentity.HalfGrid

/-! # From short-box samples to the original constrained lattice sum

The argument invokes both extrapolations from the December 15 supplement.
Its input contract concerns endpoint samples, never the original interval
restricted sum. The accumulation in this module uses exact complex weights.
-/

noncomputable section
namespace ECSolve.Damping
open Real Finset Windows
open ECIdentity.HalfGrid (Choices Accurate assembled levels depth firstDenominator)

variable {Z : Type*} {h d : ℕ} (a : Fin h → Axis)
    (J : Z → Fin h → ℕ) (u : Z → ℂ) (w : Fin d → Interval) (x : Z → Fin d → ℤ)

def lengths (i : Fin d) := (w i).len
def starts (i : Fin d) := (w i).left
def scales (M b : ℕ) := levels (M+b+Fintype.card (Fin d)+32) (lengths w)

def outer (M b : ℕ) := 1024 * (M+b+5*Fintype.card (Fin d) +
  Nat.clog 2 (Fintype.card (Choices (scales w M b))) + 32)

def radius (M b : ℕ) := 16 * outer w M b + b + 20*Fintype.card (Fin d) + 32
def modes (M b : ℕ) := 8 * radius w M b * radius w M b
def inner (M b : ℕ) := depth (16 * outer w M b) b (modes w M b) (Fintype.card (Fin d))
def first (M b : ℕ) := firstDenominator (modes w M b) (inner w M b)

abbrev Samples (M b : ℕ) := Choices (scales w M b) → ℕ → ℕ → (Fin d → Bool) → ℂ

def fit (M b : ℕ) (v : Z → ℂ) (s : Samples w M b) :=
  Accurate v x (starts w) (lengths w) (scales w M b) (radius w M b) (outer w M b)
    (inner w M b) (first w M b) s

def assemble (M b : ℕ) (s : Samples w M b) :=
  assembled (outer w M b) (inner w M b) (first w M b) s

theorem assembled_error {M b : ℕ} {v : Z → ℂ} {s : Samples w M b}
    (hv : Summable (fun z => ‖v z‖)) (hb : ∑' z, ‖v z‖ ≤ 2^b)
    (hf : fit w x M b v s) :
    ‖assemble w M b s - restricted w x v‖ ≤ 1 / (2:ℝ)^M := by
  have he : restricted w x v = ECIdentity.HalfGrid.exactSum v x (starts w) (lengths w) := by
    apply tsum_congr
    intro z
    simp only [indicator, Complex.ofReal_prod, Interval.cut_eq,
      ECIdentity.HalfGrid.hit, starts, lengths]
    rfl
  rw [he]
  exact (ECIdentity.HalfGrid.prescribed_windows M b v x (starts w) (lengths w) hv hb
    (fun i => (w i).positive) s hf (assemble w M b s)
    (by change ‖assemble w M b s - assemble w M b s‖ ≤ _; rw [sub_self, norm_zero]; positivity)).le

def bits (p b r : ℕ) := weightBits a (precision h p b r) r + (p+5)
def damping (h p b r : ℕ) := π * precision h p b r

abbrev Data (p b r : ℕ) := Frequency a → Samples w (bits a p b r) b

def evaluate (p b r : ℕ) (s : Data a w p b r) :=
  ∑ i, weight a (damping h p b r) i * assemble w (bits a p b r) b (s i)

def valid (p b r : ℕ) (s : Data a w p b r) :=
  ∀ i, fit w x (bits a p b r) b (integrand a (damping h p b r) J u i) (s i)

theorem evaluate_error (hh : 0 < h) {p b r : ℕ} {s : Data a w p b r}
    (hw : ∀ i, ∀ j < (a i).width, ‖(a i).weight j‖ ≤ 2^r)
    (hs : Summable (mass a π J u)) (hb : ∑' z, mass a π J u z ≤ 2^b)
    (hv : valid a J u w x p b r s) :
    ‖evaluate a w p b r s - exactSum a J (masked u w x)‖ ≤ 1 / (2:ℝ)^(p+4) := by
  let t := damping h p b r
  have h₁ : (1:ℝ) ≤ precision h p b r := by exact_mod_cast (by unfold precision; omega :
    1 ≤ precision h p b r)
  have ht : π ≤ t := le_mul_of_one_le_right Real.pi_pos.le h₁
  have htt := Real.pi_pos.le.trans ht
  have hmask := masked_le a π J u w x
  have hs₀ := Summable.of_nonneg_of_le (fun z => by unfold mass; positivity) hmask hs
  have hd := dyadic_error a J _ hh p b r hw hs₀ ((hs₀.tsum_le_tsum hmask hs).trans hb)
  have hg (i : Frequency a) (z : Z) : ‖integrand a t J u i z‖ ≤ mass a π J u z := by
    refine (integrand_bound a t J u htt i z).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (energy_nonneg a _))
  have hpt (i : Frequency a) :
      ‖assemble w (bits a p b r) b (s i) - response a t J (masked u w x) i‖ ≤
        1 / (2:ℝ)^bits a p b r := by
    have hi := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hg i) hs
    rw [response_eq]
    exact assembled_error w x hi ((hi.tsum_le_tsum (hg i) hs).trans hb) (hv i)
  have hm : (∑ i, ‖weight a t i‖) ≤ 2 ^ weightBits a (precision h p b r) r :=
    (weight_mass a (by positivity) htt hw).trans (weightBound_le a _ r)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (transform a t J (masked u w x)) _).trans ?_
  have he : ‖evaluate a w p b r s - transform a t J (masked u w x)‖ ≤ 1 / (2:ℝ)^(p+5) := by
    rw [evaluate, transform, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, ‖weight a t i‖ * (1/(2:ℝ)^bits a p b r) := by
        apply sum_le_sum
        intro i _
        unfold t
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (hpt i) (norm_nonneg _)
      _ = _ * _ := Finset.sum_mul _ _ _ |>.symm
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq ?_
        rw [bits, pow_add (2:ℝ) (weightBits a _ _)]
        field_simp
  refine (add_le_add he hd).trans_eq ?_
  rw [pow_add, pow_add]
  ring

end ECSolve.Damping
