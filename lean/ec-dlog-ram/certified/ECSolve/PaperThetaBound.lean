import ECSolve.PaperGamma
import ECSolve.PaperTheta

/-! Characteristic-zero half of Lemma 5.1, conditional only on modularity
of the individual residue theta series with the stated q-expansion. -/
namespace ECSolve.ShortBox.Theta
open UpperHalfPlane ModularForm
open scoped MatrixGroups
variable (A m : ℕ)

def level := 4*(A^2+1)
instance : NeZero (level A) := ⟨by unfold level; positivity⟩

abbrev Form := ModularForm (ECSolve.Theta.group (level A)) (m:ℤ)

def Realized : Prop :=
  ∀ z : Label A m, ∃ f : Form A m,
    ∀ j, (qExpansion 1 f).coeff j = (coeff A z j:ℂ)

theorem combine (h : Realized A m) (b : Label A m → ℚ) :
    ∃ f : Form A m, ∀ j, (qExpansion 1 f).coeff j =
      ((∑ z, coeff A z j * b z : ℚ):ℂ) := by
  choose F hF using h
  refine ⟨∑ z, (b z:ℂ) • F z, fun j => ?_⟩
  let P := ECSolve.Theta.period (level A)
  rw [← qExpansionAddHom_apply one_pos P, map_sum, map_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro z _
  rw [qExpansionAddHom_apply,FunLike.coe_smul,ModularForm.qExpansion_smul one_pos P,
    PowerSeries.coeff_smul,hF,smul_eq_mul,mul_comm]

theorem vanishing (h : Realized A m) : Vanishing A m (cutoff A m) := by
  intro b hb
  obtain ⟨f,hf⟩ := combine A m h b
  have hi : m * (level A)^2 / 12 ≤ cutoff A m := by
    unfold cutoff level
    rw [show m * (4*(A^2+1))^2 = 4*(4*m*(A^2+1)^2) by ring]
    omega
  have he : f = 0 := by
    apply ECSolve.Theta.sturm (H := cutoff A m) (by positivity) f (ECSolve.Theta.period _)
    · rw [Int.toNat_natCast]
      exact (Nat.div_le_div_right (Nat.mul_le_mul_left m (ECSolve.Theta.index_le _))).trans hi
    · intro j hj
      rw [hf,hb j hj,Rat.cast_zero]
  intro j
  have hz := hf j
  rw [he,FunLike.coe_zero,UpperHalfPlane.qExpansion_zero,map_zero] at hz
  exact_mod_cast hz.symm

theorem rational_shell_law (h : ∀ A, 2 ≤ A → Even A → Realized A m) : ShellLaw ℚ m :=
  fun a ha he => relations_of_vanishing a _ (vanishing a m (h a ha he))

end ECSolve.ShortBox.Theta
