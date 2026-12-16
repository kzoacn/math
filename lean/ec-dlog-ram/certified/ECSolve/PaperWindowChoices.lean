import ECSolve.PaperWindowLayout
import ECSolve.PaperBranchEvaluate

namespace ECSolve.ShortBox.Window
open Gaussian.Gram Gaussian.Gram.RatForm BinaryEC.Duplication Finset
open ECIdentity.HalfGrid (Choice Choices choiceSign leftEnd rightEnd coordinate
  signedWeight selectedX selectedY)
variable {l d J : ℕ}

def normalizeRow (f : Aff l) (a : ℤ) (L : ℕ) :=
  (f.add (Aff.const (-(a:ℚ)+1/2))).scale (1/L)

def leftRow (f : Aff l) : Choice J → Aff l
  | none => f
  | some (j,b) => (if b then f.add (Aff.const (-1)) else f).scale (2^(j.val+1))

def rightRow (f : Aff l) (c : Choice J) :=
  if c.isSome then (leftRow f c).scale (1/2) else (leftRow f c).add (Aff.const (-1))

def signArg : Choice J → ℚ
  | some (_,true) => 1/2
  | _ => 0

theorem sign_factor (c : Choice J) : factor 0 (signArg c) = choiceSign c := by
  have h : BinaryEC.Duplication.wave ((1/2:ℚ):ℝ) = -1 := by
    rw [BinaryEC.Duplication.wave]
    push_cast
    rw [show (2:ℂ)*Real.pi*(1/2) = Real.pi by ring,Complex.exp_pi_mul_I]
  rcases c with _ | ⟨j,_|_⟩ <;> simp only [factor,decay,signArg,choiceSign,h] <;>
    simp [BinaryEC.Duplication.wave]

variable (f : Aff l) (v : BinaryEC.Duplication.Vec l)

theorem normalize_eq (q a : ℤ) (L : ℕ) (hf : f.eval v = q) :
    (normalizeRow f a L).eval v = coordinate q a L := by
  simp [normalizeRow,hf,coordinate]
  ring

theorem left_eq (c : Choice J) : (leftRow f c).eval v = leftEnd (f.eval v) c := by
  rcases c with _ | ⟨j,_|_⟩ <;> simp [leftRow,leftEnd,sub_eq_add_neg]

theorem right_eq (c : Choice J) : (rightRow f c).eval v = rightEnd (f.eval v) c := by
  unfold rightRow rightEnd
  split <;> simp [left_eq] <;> ring

variable {L : Fin d → ℕ} (c : Choices L)
def signPhase (Q : Quad l) := Q.add (Quad.affine (Aff.const (∑ i, signArg (c i))))

theorem signPhase_eq (Q : Quad l) (g : ℝ) :
    factor g ((signPhase c Q).eval v) =
      factor g (Q.eval v) * ∏ i, (choiceSign (c i):ℂ) := by
  simp only [signPhase,Quad.eval_add,Quad.eval_affine,Aff.eval_const,Rat.cast_sum]
  have h := factor_sum (fun _ : Fin d => 0) (fun j => (signArg (c j):ℝ))
  simp only [sum_const_zero,sign_factor] at h
  rw [← h,← factor_add,add_zero]

open Damping Windows ECIdentity.ShortWindow
variable {Z : Type} {N n : ℕ} (E : Lattice l ≃ Z) (S : Squares l N) (Q : Quad l)
  (F : Row l d) (w : Fin d → Interval) (u : Z → ℂ) (x : Z → Fin d → ℤ)

def normalized (j : Fin d) := normalizeRow (F j) (starts w j) (lengths w j)

noncomputable def choiceSample (ε D : ℚ) (M : ℕ) (b : Fin d → Bool)
    (e k : ℕ) (a r : Vec (d+d))
    (i : ((Expansion.expand (build ℂ (d+d) n e)).intervals a r).ι) (p t : ℕ) :=
  sample S (signPhase c Q) (fun j => leftRow (normalized F w j) (c j))
    (fun j => rightRow (normalized F w j) (c j)) ε D M b e k a r i p t

theorem choiceSample_error (ε D : ℚ) (M : ℕ) (b : Fin d → Bool)
    (e k : ℕ) (a r : Vec (d+d))
    (i : ((Expansion.expand (build ℂ (d+d) n e)).intervals a r).ι) (p t : ℕ)
    (he : 0 ≤ ε) (hs : Summable fun j => ‖u j‖) (hr : ∑' j, ‖u j‖ ≤ 2^t)
    (hw : ∀ j, 0 ≤ S.weight j)
    (hu : ∀ v, u (E v) = factor (S.energy (embed v)) (Q.eval (embed v)))
    (hx : ∀ v j, (F j).eval (embed v) = x (E v) j) :
    ‖toC (choiceSample c S Q F w ε D M b e k a r i p t) -
      Endpoint.contribution ((Expansion.expand (build ℂ (d+d) n e)).intervals a r)
        (Endpoint.kernel (signedWeight u c) (selectedX (coordsAt w x) c)
          (selectedY (coordsAt w x) c) ε D M b) k i‖ ≤ 1/(2:ℝ)^p := by
  apply sample_error E S _ _ _ ε D M b e k a r i _ _ _ p t he _ _ hw
  · intro v
    rw [signPhase_eq,signedWeight,hu]
  · intro v j
    rw [left_eq,normalized,normalize_eq _ _ _ _ _ (hx v j)]
    rfl
  · intro v j
    rw [right_eq,normalized,normalize_eq _ _ _ _ _ (hx v j)]
    rfl
  · simpa only [ECIdentity.HalfGrid.signedWeight_norm] using hs
  · simpa only [ECIdentity.HalfGrid.signedWeight_norm] using hr

end ECSolve.ShortBox.Window
