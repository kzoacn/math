import ECSolve.Panel
import Mathlib.Algebra.Polynomial.Roots

/-!
# A fixed-size seed search

Nine distinct field elements suffice. No generator of the multiplicative
group and no factorization of the field cardinality minus one are needed.
-/

noncomputable section
namespace ECSolve.Chart

open Polynomial ECIdentity.NodalDet
variable {K : Type*} [Field K]

theorem trial (f : Fin 9 → K) (hf : Function.Injective f) :
    ∃ i, f i ≠ 0 ∧ (f i)^3 ≠ 1 ∧ (f i)^4 ≠ 1 := by
  let p : K[X] := X * (X^3-C 1) * (X^4-C 1)
  have h₁ := (monic_X_pow_sub_C (1:K) (by decide : (3:ℕ) ≠ 0)).ne_zero
  have h₂ := (monic_X_pow_sub_C (1:K) (by decide : (4:ℕ) ≠ 0)).ne_zero
  have ht : p.natDegree = 8 := by
    rw [show p = _ from rfl,natDegree_mul (mul_ne_zero X_ne_zero h₁) h₂,
      natDegree_mul X_ne_zero h₁,natDegree_X,natDegree_X_pow_sub_C,natDegree_X_pow_sub_C]
  have hp : p ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero h₁) h₂
  by_contra hn
  refine hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hf (fun i => ?_)
    (by rw [ht,Fintype.card_fin];decide))
  by_contra hh
  have h : f i * ((f i)^3 - 1) * ((f i)^4 - 1) ≠ 0 := by simpa [p] using hh
  exact hn ⟨i,left_ne_zero_of_mul (left_ne_zero_of_mul h),
    sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
    sub_ne_zero.mp (right_ne_zero_of_mul h)⟩

theorem pair_seeds {x : K} (h : x ≠ 0) (h₃ : x^3 ≠ 1) (h₄ : x^4 ≠ 1) :
    Seeds ![x,x^2] 0 := by
  have h₂ : 1-x^2 ≠ 0 := by
    intro hh
    exact h₄ (by rw [show x^4 = (x^2)^2 by ring,← sub_eq_zero.mp hh,one_pow])
  have hm₂ : 1+x^2 ≠ 0 := by
    intro hh
    apply h₄
    rw [show x^4 = (x^2)^2 by ring,eq_neg_of_add_eq_zero_right hh,neg_sq,one_pow]
  have h₁ : 1-x ≠ 0 := by
    intro hh
    exact h₂ (by rw [← sub_eq_zero.mp hh,one_pow,sub_self])
  have hm : x+1 ≠ 0 := by
    intro hh
    exact h₂ (by rw [eq_neg_of_add_eq_zero_left hh,neg_sq,one_pow,sub_self])
  have ht : x^2+x+1 ≠ 0 := by
    intro hh
    exact h₃ (by linear_combination (x-1)*hh)
  have hd : nodalX (x^2) ≠ nodalX x := by
    rw [← sub_ne_zero, nodalX_difference _ _ (sub_ne_zero.mp h₁).symm (sub_ne_zero.mp h₂).symm]
    apply div_ne_zero _ (mul_ne_zero (pow_ne_zero _ h₁) (pow_ne_zero _ h₂))
    rw [show x^2-x = x*(x-1) by ring,show x*x^2=x^3 by ring]
    exact mul_ne_zero (mul_ne_zero h (sub_ne_zero.mpr (sub_ne_zero.mp h₁).symm))
      (sub_ne_zero.mpr h₃.symm)
  refine ⟨⟨h,h₁,hm,ht⟩,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact h
    exact pow_ne_zero _ h
  · intro i
    fin_cases i
    · exact h₁
    exact h₂
  · intro i
    fin_cases i
    · exact (add_comm (1:K) x).symm ▸ hm
    exact hm₂
  intro i j hij
  fin_cases i <;> fin_cases j
  · contradiction
  · exact hd.symm
  · exact hd
  contradiction

theorem seeds_of_card [Fintype K] (hq : 9 ≤ Fintype.card K) :
    ∃ z : Fin 2 → K, Seeds z 0 := by
  let g := (Fin.castLEEmb hq).trans (Fintype.equivFin K).symm.toEmbedding
  obtain ⟨i,hi,h₃,h₄⟩ := trial g g.injective
  exact ⟨_,pair_seeds hi h₃ h₄⟩

end ECSolve.Chart
