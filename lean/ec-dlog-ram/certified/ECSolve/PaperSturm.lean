import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.OrderAtInfty
import Mathlib.NumberTheory.ModularForms.NormTrace
open UpperHalfPlane ModularForm SlashInvariantForm SlashInvariantFormClass
  ModularFormClass OnePoint Filter Asymptotics
open scoped MatrixGroups

namespace ECSolve.Theta
open Finset
variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
local notation "Q" => 𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ

theorem norm_growth (f : ModularForm Γ k) :
    (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) =O[atImInfty] (f : ℍ → ℂ) := by
  classical
  let := Fintype.ofFinite Q
  have hb (q : Q) : IsBoundedAtImInfty (quotientFunc f q) := by
    induction q using Quotient.inductionOn with
    | _ h =>
      rw [quotientFunc_mk]
      obtain ⟨γ,hγ⟩ := h.property
      rw [← hγ, ← map_inv]
      exact bdd_at_infty_slash f γ⁻¹
  let a : Q := ⟦(1 : 𝒮ℒ)⟧
  have ha : quotientFunc f a = (f : ℍ → ℂ) := by simp [a]
  have ho : (fun x => ∏ q ∈ univ.erase a, quotientFunc f q x) =O[atImInfty]
      (fun _ => (1:ℂ)) := by
    have he := IsBigO.finsetProd (s := univ.erase a) (f := fun q : Q => quotientFunc f q)
      (g := fun _ _ => (1:ℝ)) (fun q _ => hb q)
    simpa using he
  rw [ModularForm.coe_norm, ← mul_prod_erase _ _ (mem_univ a), ha]
  simpa [Pi.mul_def, Finset.prod_fn] using
    (isBigO_refl (f : ℍ → ℂ) atImInfty).mul ho

theorem order_norm (f : ModularForm Γ k) (hΓ : (1:ℝ) ∈ Γ.strictPeriods) :
    (qExpansion 1 f).order ≤ (qExpansion 1 (ModularForm.norm 𝒮ℒ f)).order := by
  have h := (norm_growth f).orderAtInfty_le
  rw [orderAtInfty_eq_qExpansion_order one_pos (periodic_comp_ofComplex f hΓ)
      (holo f) (bdd_at_infty f),
    orderAtInfty_eq_qExpansion_order one_pos
      (periodic_comp_ofComplex _ one_mem_strictPeriods_SL)
      (holo _) (bdd_at_infty _)] at h
  simpa using h

theorem sturm (hk : 0 ≤ k) (f : ModularForm Γ k) (hΓ : (1:ℝ) ∈ Γ.strictPeriods)
    {H : ℕ} (hi : k.toNat * Nat.card Q / 12 ≤ H)
    (h : ∀ j ≤ H, (qExpansion 1 f).coeff j = 0) : f = 0 := by
  have ho : (↑(H+1) : ℕ∞) ≤ (qExpansion 1 f).order := by
    apply PowerSeries.le_order
    intro i hh
    apply h
    exact Nat.le_of_lt_succ (by exact_mod_cast hh)
  apply DFunLike.coe_injective
  rw [FunLike.coe_zero, ← ModularForm.norm_eq_zero_iff 𝒮ℒ f]
  apply ModularForm.sturm_bound_levelOne
  refine lt_of_lt_of_le ?_ (ho.trans (order_norm f hΓ))
  rw [Int.toNat_mul hk (by positivity), Int.toNat_natCast]
  exact_mod_cast Nat.lt_succ_of_le hi

end ECSolve.Theta
