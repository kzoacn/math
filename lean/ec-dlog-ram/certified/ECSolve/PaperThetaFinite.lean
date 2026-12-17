import ECSolve.PaperThetaProduct

/-! Existence of rational weights without any modularity hypothesis.
The stabilization argument alone does not give a numerical cutoff. -/
namespace ECSolve.ShortBox.Theta
variable (A m : ℕ)

def kernel (H : ℕ) : Submodule ℚ (Label A m → ℚ) where
  carrier := {b | ∀ j ≤ H, ∑ z, coeff A z j * b z = 0}
  zero_mem' := by simp
  add_mem' := by
    intro b c hb hc j hj
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hb j hj,hc j hj,add_zero]
  smul_mem' := by
    intro a b hb j hj
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (coeff A _ _) a,← Finset.mul_sum,
      hb j hj,mul_zero]

theorem finite_vanishing : ∃ H, Vanishing A m H := by
  let chain : ℕ →o (Submodule ℚ (Label A m → ℚ))ᵒᵈ :=
    ⟨fun H => OrderDual.toDual (kernel A m H),
      fun _ _ h => show kernel A m _ ≤ kernel A m _ from
        fun _ hb j hj => hb j (hj.trans h)⟩
  obtain ⟨H,hH⟩ := IsArtinian.monotone_stabilizes chain
  refine ⟨H, fun b hb j => ?_⟩
  have he : kernel A m H = kernel A m (max H j) := hH _ (le_max_left _ _)
  have h : b ∈ kernel A m H := hb
  rw [he] at h
  exact h j (le_max_right _ _)

theorem finite_weights :
    ∃ H, ∃ c : Fin (H+1) → ℚ, ∀ z : Label A m, ∑ j, c j * coeff A z j = 1 := by
  obtain ⟨H,h⟩ := finite_vanishing A m
  obtain ⟨c,hc⟩ := Shell.common (counts A H ℚ (m := m)) (relations_of_vanishing A H h)
  exact ⟨H,c,fun z => by simpa only [truncate] using hc z⟩

theorem sharp_weights (h : Realized A 1) :
    ∃ c : Fin (cutoff A (m+1)+1) → ℚ, ∀ z : Label A (m+1), ∑ j, c j * coeff A z j = 1 := by
  obtain ⟨c,hc⟩ := Shell.common (counts A (cutoff A (m+1)) ℚ (m := m+1))
    (relations_of_vanishing A _ (vanishing A _ (product h m)))
  exact ⟨c,fun z => by simpa only [truncate] using hc z⟩

end ECSolve.ShortBox.Theta
