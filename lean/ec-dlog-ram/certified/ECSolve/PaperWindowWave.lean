import ECSolve.PaperWindowApprox
import ECSolve.PaperLLLAssemble

noncomputable section
namespace ECSolve.ShortBox.Window
open Gaussian.Gram BinaryEC.Duplication Finset Real
open ECIdentity.HalfGrid (angle)
variable {d h : ℕ}

def factor (g q : ℝ) := decay g * wave q

theorem factor_add (g q g' q' : ℝ) :
    factor (g+g') (q+q') = factor g q * factor g' q' := by
  simp only [factor,decay_add,wave,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  ring1

theorem factor_sum (g q : Fin d → ℝ) :
    factor (∑ i, g i) (∑ i, q i) = ∏ i, factor (g i) (q i) := by
  generalize (univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty => simp [factor,decay,wave]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,prod_insert hi,factor_add,ih]

theorem mode_factor (ε D x y : ℝ) (M : ℕ) (b : Bool) (j k : ℤ) :
    ECIdentity.HalfGrid.damping ε x * Endpoint.integerMode D x y M b j k =
    factor (ε*x^2 + ((j:ℝ)+1/2)^2/D^2)
      (((j:ℝ)+1/2)*((if b then y else x)/D + (k:ℝ)/M)) := by
  rw [ECIdentity.HalfGrid.damping,Endpoint.integerMode,ECIdentity.HalfGrid.weight,
    factor,decay,wave,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  · congr 1; ring1
  · unfold angle
    push_cast
    ring1

variable (a : Fin h → Damping.Axis) (i : Damping.Frequency a)
def phaseArg (v : Fin h → ℕ) : ℝ :=
  ∑ j, ((i j).val:ℝ)*v j/(a j).period h

theorem phase_eq (v : Fin h → ℕ) :
    Damping.phase a i v = wave (phaseArg a i v) := by
  unfold Damping.phase wave phaseArg
  rw [mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  apply prod_congr rfl
  intro j _
  have he := ZMod.stdAddChar_coe (N := (a j).period h) (((i j).val:ℤ)*v j)
  simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at he
  rw [Damping.Axis.wave,he]
  push_cast
  congr 1
  ring1

theorem integrand_factor {Z : Type} (J : Z → Fin h → ℕ) (u : Z → ℂ)
    (s : ℕ) (z : Z) (g q : ℝ) (hu : u z = factor g q) :
    Damping.integrand a (π*s) J u i z =
      factor (g + s*Damping.energy a (J z)) (q + phaseArg a i (J z)) := by
  rw [Damping.integrand,hu,phase_eq,factor_add]
  simp only [factor,decay,neg_mul,mul_assoc]

open Gaussian.Gram.RatForm
variable {Z : Type} {l N : ℕ}

theorem gaussian_response (J : Z → Fin h → ℕ) (u : Z → ℂ) (s p : ℕ)
    (hs : 1 ≤ s) (hm : Summable (Damping.mass a π J u))
    (E : Lattice l ≃ Z) (S : Squares l N) (Q : Quad l)
    (hw : ∀ j, 0 ≤ S.weight j)
    (he : ∀ x, Damping.integrand a (π*s) J u i (E x) =
      factor (S.energy (embed x)) (Q.eval (embed x))) :
    ‖toC (S.evaluate Q p) - Damping.response a (π*s) J u i‖ ≤ 1/(2:ℝ)^p := by
  have ht : π ≤ π*s := le_mul_of_one_le_right pi_pos.le (by exact_mod_cast hs)
  have hb (z : Z) : ‖Damping.integrand a (π*s) J u i z‖ ≤ Damping.mass a π J u z := by
    refine (Damping.integrand_bound a _ J u (pi_pos.le.trans ht) i z).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
      (Damping.energy_nonneg a _))
  have hc : Summable fun x : Lattice l => ‖decay (S.energy (embed x))‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (E.summable_iff.mpr hm)
    intro x
    simpa only [he,factor,norm_mul,wave_norm,mul_one,Function.comp_apply] using hb (E x)
  rw [Damping.response,← E.tsum_eq]
  simp_rw [he]
  exact S.evaluate_error Q p hw hc

end ECSolve.ShortBox.Window
