import ECSolve.Integration
import ECSolve.Present

/-!
# Interpretation over every finite field

One presentation of K works with every curve and every pair of points.
An arbitrary presentation and a field isomorphism to K work as well.
The selected presentation specifies how the input is written. Computing
coordinates from a black-box field is outside this representation model.
-/

namespace ECSolve.Specification
open Primary Present Turing WeierstrassCurve

universe u

theorem every_field (K : Type u) [Field K] [Fintype K] :
    ∃ F : Presentation, F.q = Fintype.card K ∧ CharP K F.p ∧ Nonempty (F.K ≃+* K) :=
  Present.exists_field K

/-- Coordinates are interpreted by the indicated isomorphism. No additional
curve, point, order or subgroup conditions appear inside the machine. -/
def AllFieldsAt (c : ℝ) : Prop :=
  ∃ a s : ℕ, ∃ M : TM0.Machine (Fin (a+3)) (Fin (s+1)), ∃ t : ℕ → ℕ,
    rate t c ∧
    ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (F : Presentation)
      (e : F.K ≃+* K) (W : Affine K) (hd : W.Δ ≠ 0) (P Q : W.Point),
      let D := Present.input e hd P Q
      ∃ r : ℕ, ∃ z : Option ℕ,
        IsLeast {i : ℕ | 0 < i ∧ i • P = 0} r ∧
        (z = none ↔ ¬ ∃ i : ℕ, i • P = Q) ∧
        (∀ i : ℕ, z = some i ↔ i • P = Q ∧ ∀ j : ℕ, j • P = Q → i ≤ j) ∧
        halts M (input D) (pair (number r) (output z)) (t (Fintype.card K))

theorem OrderAndSearchAt.all_fields {c : ℝ} (h : OrderAndSearchAt c) :
    AllFieldsAt.{u} c := by
  obtain ⟨a,s,M,t,ht,hM⟩ := h
  refine ⟨a,s,M,t,ht,?_⟩
  intro K _ _ _ F e W hd P Q
  let D := Present.input e hd P Q
  let hD : Cover D P Q := cover e hd P Q
  obtain ⟨r,z,⟨hr,h₀,h₁⟩,hm⟩ := hM D
  have hperiod : {i : ℕ | 0 < i ∧ i • D.P = 0} = {i : ℕ | 0 < i ∧ i • P = 0} := by
    ext i
    simp only [Set.mem_setOf_eq,hD.kill_base]
  rw [hperiod] at hr
  rw [hD.size] at hm
  exact ⟨r,z,hr,h₀.trans hD.absent,fun i => by simpa only [hD.hits] using h₁ i,hm⟩

theorem presentation_independent {K : Type u} [Field K] [DecidableEq K] {W : Affine K}
    {P Q : W.Point} {D E : CurveInput} (h : Cover D P Q) (g : Cover E P Q) :
    Algorithm.run D = Algorithm.run E := by
  rw [Algorithm.run_eq, Algorithm.run_eq]
  exact h.independent g

end ECSolve.Specification
