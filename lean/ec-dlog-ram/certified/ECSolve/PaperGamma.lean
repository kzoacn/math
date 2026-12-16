import ECSolve.PaperSturm
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

namespace ECSolve.Theta
open scoped MatrixGroups
open CongruenceSubgroup Matrix
abbrev group (N : ℕ) := (Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
variable (N : ℕ)

theorem period : (1:ℝ) ∈ (group N).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine Subgroup.mem_map.mpr ⟨ModularGroup.T,?_,?_⟩
  · simp [Gamma1_mem,ModularGroup.T]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.T]

theorem same_column (x y : SL(2, ℤ))
    (h : ∀ i, (x i 0 : ZMod N) = (y i 0 : ZMod N)) : x⁻¹*y ∈ Gamma1 N := by
  have he (i : Fin 2) : ((x⁻¹*y) i 0 : ZMod N) = ((x⁻¹*x) i 0 : ZMod N) := by
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,h]
  rw [Gamma1_mem]
  have ha := he 0
  have hb := he 1
  simp at ha hb
  refine ⟨ha,?_,hb⟩
  have hd := (x⁻¹*y).property
  rw [Matrix.det_fin_two] at hd
  have hh := congrArg (fun z : ℤ => (z:ZMod N)) hd
  simpa [ha,hb] using hh

theorem index_le [NeZero N] :
    Nat.card (𝒮ℒ ⧸ (group N).subgroupOf 𝒮ℒ) ≤ N^2 := by
  classical
  let Q := 𝒮ℒ ⧸ (group N).subgroupOf 𝒮ℒ
  have lift (q : Q) : ∃ x : SL(2, ℤ), Matrix.SpecialLinearGroup.mapGL ℝ x = q.out.val :=
    q.out.property
  choose rep hr using lift
  let code := fun q i => (rep q i 0 : ZMod N)
  have hi : Function.Injective code := by
    intro a b he
    have h : (↑a.out : Q) = ↑b.out := by
      apply QuotientGroup.eq.mpr
      change (a.out.val)⁻¹ * b.out.val ∈ group N
      exact Subgroup.mem_map.mpr ⟨_,same_column N (rep a) (rep b) (congrFun he ·),
        by rw [map_mul,map_inv,hr,hr]⟩
    simpa only [Quotient.out_eq] using h
  simpa [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card] using
    Nat.card_le_card_of_injective code hi

end ECSolve.Theta
