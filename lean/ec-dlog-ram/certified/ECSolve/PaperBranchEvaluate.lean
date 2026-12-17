import ECSolve.PaperEndpoint

/-! Propagate errors on individual signed branches through the two
extrapolations and the outer damped Fourier reduction. -/
noncomputable section
namespace ECSolve.Damping
open ShortBox ShortBox.Endpoint Windows Real
open ECIdentity.HalfGrid (Choices selectedX selectedY signedWeight coordinate)
variable {Z : Type*} {h d : ℕ} (a : Fin h → Axis)
    (J : Z → Fin h → ℕ) (u : Z → ℂ) (w : Fin d → Interval) (x : Z → Fin d → ℤ)

def exponent (M b : ℕ) :=
  Nat.clog 2 (max (modes w M b) (first w M b + inner w M b))

abbrev Schedule (M b : ℕ) := Plan ℂ (d+d) (2*width (exponent w M b))

theorem has_schedule (M b : ℕ) (hd : 0 < d) :
    ∃ P : Schedule w M b, Scheduled P := exists_plan d _ hd

abbrev Inputs (M b : ℕ) (P : Schedule w M b) :=
  Choices (scales w M b) → Values P (radius w M b) (first w M b)

def coordsAt (v : Z) (i : Fin d) := coordinate (x v i) (starts w i) (lengths w i)

def branchFit (M b : ℕ) (P : Schedule w M b) (g : Z → ℂ) (s : Inputs w M b P) :=
  ∀ c, Precise (signedWeight g c) (selectedX (coordsAt w x) c) (selectedY (coordsAt w x) c)
    P (radius w M b) (outer w M b) (inner w M b) (first w M b) (s c)

def gather (M b : ℕ) (P : Schedule w M b) (s : Inputs w M b P) : Samples w M b :=
  fun c => collect P (radius w M b) (first w M b) (s c)

theorem gather_fit {M b : ℕ} (P : Schedule w M b) (hp : Scheduled P)
    (g : Z → ℂ) (s : Inputs w M b P) (hs : branchFit w x M b P g s) :
    fit w x M b g (gather w M b P s) := by
  intro c
  have he : max (modes w M b) (first w M b + inner w M b) ≤ 2^exponent w M b :=
    Nat.le_pow_clog (by decide) _
  have hj : (modes w M b : ℤ) ≤ width (exponent w M b) := by
    unfold width
    exact_mod_cast (le_max_left _ _).trans he
  have hm : ((first w M b + inner w M b : ℕ):ℤ) ≤ width (exponent w M b) := by
    unfold width
    exact_mod_cast (le_max_right _ _).trans he
  exact sample_accuracy _ _ _ P hp _ _ _ _ hj hm _ (hs c)

theorem branch_error (hh : 0 < h) {p b r : ℕ}
    (P : Schedule w (bits a p b r) b) (hp : Scheduled P)
    (s : Frequency a → Inputs w (bits a p b r) b P)
    (hw : ∀ i, ∀ j < (a i).width, ‖(a i).weight j‖ ≤ 2^r)
    (hs : Summable (mass a π J u)) (hb : ∑' z, mass a π J u z ≤ 2^b)
    (hv : ∀ i, branchFit w x (bits a p b r) b P
      (integrand a (damping h p b r) J u i) (s i)) :
    ‖evaluate a w p b r (fun i => gather w _ _ P (s i)) -
      exactSum a J (masked u w x)‖ ≤ 1/(2:ℝ)^(p+4) :=
  evaluate_error a J u w x hh hw hs hb (fun i => gather_fit w x P hp _ _ (hv i))

end ECSolve.Damping
