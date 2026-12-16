import ECSolve.PaperWindowChoices

noncomputable section
namespace ECSolve.ShortBox.Window
open Gaussian.Gram Gaussian.Gram.RatForm BinaryEC.Duplication Damping Windows
open ECIdentity.ShortWindow
open ECIdentity.HalfGrid (Choices signedWeight selectedX selectedY)
variable {l d N : ℕ}

def transport {P T : Expansion (d+d)} (h : P = T) (f : P.ι → ℚ × ℚ) : T.ι → ℚ × ℚ :=
  h ▸ f

theorem transport_error {P T : Expansion (d+d)} (h : P = T) (f : P.ι → ℚ × ℚ)
    (g : Vec (d+d) → ℂ) (e p : ℕ)
    (hf : ∀ i, ‖toC (f i) - Endpoint.contribution P g e i‖ ≤ 1/(2:ℝ)^p) (i : T.ι) :
    ‖toC (transport h f i) - Endpoint.contribution T g e i‖ ≤ 1/(2:ℝ)^p := by
  subst T
  exact hf i

theorem expansion_cast {m : ℕ} {a b : ℤ} (h : a = b) (p : Plan ℂ m a) :
    Expansion.expand p = Expansion.expand (h ▸ p : Plan ℂ m b) := by
  subst b
  rfl

theorem branch_eq (d e J M : ℕ) :
    (Expansion.expand (build ℂ (d+d) (2*Nat.clog 2 (e+1)) (e+1))).intervals
      (Endpoint.lower d J) (Endpoint.upper d J M) =
    Endpoint.branches (schedule d e) J M := by
  unfold Endpoint.branches schedule
  rw [← expansion_cast]

variable {Z : Type} {L : Fin d → ℕ} (c : Choices L)
  (E : Lattice l ≃ Z) (S : Squares l N) (Q : Quad l)
  (F : Row l d) (w : Fin d → Interval) (u : Z → ℂ) (x : Z → Fin d → ℤ)
  (e r l₀ l₁ A t : ℕ)

def budget := Endpoint.pathBits d e + ECIdentity.HalfGrid.guard (16*l₀) A l₁

def answers (j i : ℕ) (b : Fin d → Bool) :=
  transport (branch_eq d e (8*r*r) (A+i)) (fun k =>
    choiceSample c S Q F w (2+(j:ℚ)/(64*l₀)) (8*r) (A+i) b (e+1) e _ _ k
      (budget (d := d) e l₀ l₁ A) t)

theorem precise (hs : Summable fun j => ‖u j‖) (hr : ∑' j, ‖u j‖ ≤ 2^t)
    (hw : ∀ j, 0 ≤ S.weight j)
    (hu : ∀ v, u (E v) = factor (S.energy (embed v)) (Q.eval (embed v)))
    (hx : ∀ v j, (F j).eval (embed v) = x (E v) j) :
    Endpoint.Precise (signedWeight u c) (selectedX (coordsAt w x) c)
      (selectedY (coordsAt w x) c) (schedule d e) r l₀ l₁ A
      (fun j i b k => toC (answers c S Q F w e r l₀ l₁ A t j i b k)) := by
  intro j _ i _ b k _
  apply transport_error
  intro q
  have h := choiceSample_error c E S Q F w u x (2+(j:ℚ)/(64*l₀)) (8*r)
    (A+i) b (e+1) e _ _ q (budget (d := d) e l₀ l₁ A) t (by positivity) hs hr hw hu hx
  simpa only [budget,ECIdentity.HalfGrid.offset,Rat.cast_add,Rat.cast_ofNat,
    Rat.cast_div,Rat.cast_mul,Rat.cast_natCast] using h

end ECSolve.ShortBox.Window
