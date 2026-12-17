import ECSolve.PaperSphereEndToEnd
import ECSolve.Coverage

namespace ECSolve.FineDigits.Sphere.Binary
open Primary Present WeierstrassCurve
open scoped Real
universe u

/-- A change of presentation preserves both output specifications and
the field-size clock. The same four binary programs serve every field. -/
theorem all_fields :
    ∃ B : Binary, B.Valid ∧ ∃ t : ℕ → ℕ, Specification.rate t (√12) ∧
      ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K] (F : Presentation)
        (e : F.K ≃+* K) (W : Affine K) (hd : W.Δ ≠ 0) (P Q : W.Point),
        let D := Present.input e hd P Q
        ∃ r : ℕ, ∃ z : Option ℕ,
          IsLeast {i : ℕ | 0 < i ∧ i • P = 0} r ∧
          (z = none ↔ ¬ ∃ i : ℕ, i • P = Q) ∧
          (∀ i : ℕ, z = some i ↔ i • P = Q ∧ ∀ j : ℕ, j • P = Q → i ≤ j) ∧
          B.solve D false = Specification.output z ∧
          B.solve D true = Specification.pair (Specification.number r) (Specification.output z) ∧
          ∀ both : Bool, (B.timed D both).val = B.solve D both ∧
            (B.timed D both).cost ≤ t (Fintype.card K) := by
  obtain ⟨B,hB,t,ht,h⟩ := end_to_end
  refine ⟨B,hB,t,ht,?_⟩
  intro K _ _ _ F e W hd P Q D
  have hD : Cover D P Q := cover e hd P Q
  obtain ⟨r,z,⟨hr,h₀,h₁⟩,hz,hp,hc⟩ := h D
  have he : {i : ℕ | 0 < i ∧ i • D.P = 0} = {i : ℕ | 0 < i ∧ i • P = 0} := by
    ext i
    simp only [Set.mem_ofPred_eq,hD.kill_base]
  rw [he] at hr
  rw [hD.size] at hc
  exact ⟨r,z,hr,h₀.trans hD.absent,fun i => by simpa only [hD.hits] using h₁ i,hz,hp,hc⟩

end ECSolve.FineDigits.Sphere.Binary
