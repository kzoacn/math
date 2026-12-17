import ECSolve.PaperQuotientSplitNewtonHeight

namespace ECSolve.FineDigits.Signed.Compress
open Primary PaperRate TraceCRT.BinaryPT Filter

private abbrev Parameters := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def param (k : ℕ) (f : Parameters → ℕ) (p q : ℕ) :=
  min (f ((Encodable.decode p).getD default)) (overhead k q)

private theorem param_low (k : ℕ) (f : Parameters → ℕ) : Low (param k f) :=
  ⟨k,fun _ _ _ => min_le_right _ _⟩

theorem heightLimit_uniform (k : ℕ) :
    ∃ j, ∀ {q n M a A m g D Y : ℕ}, 1 < q →
      n ≤ overhead k q → a ≤ overhead k q → A ≤ overhead k q →
      m ≤ overhead k q → g ≤ overhead k q → D ≤ overhead k q →
      M ≤ overhead k q * Y^2 → (A^2+1)^g ≤ overhead k q * Y →
      heightLimit n M a A m g D ≤ overhead j q * Y^2 := by
  obtain ⟨j,hj⟩ := heightLimit_low (param_low k (·.1)) (param_low k (·.2.1))
    (param_low k (·.2.2.1)) (param_low k (·.2.2.2.1)) (param_low k (·.2.2.2.2.1))
    (param_low k (·.2.2.2.2.2)) k
  refine ⟨j,?_⟩
  intro q n M a A m g D Y hq hn ha hA hm hg hD hM hY
  have h := hj (Encodable.encode (n,a,A,m,g,D)) q hq M Y hM
  simp only [param,Encodable.encodek,Option.getD_some,min_eq_left hn,min_eq_left ha,
    min_eq_left hA,min_eq_left hm,min_eq_left hg,min_eq_left hD] at h
  exact h hY

theorem heightLimit_room (k : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ (B : Presentation), B.q = q →
      let b := bitSpan q
      let Y := radixY (PaperRate.dimension b) b
      ∀ {n M a A m g D : ℕ}, 1 < b →
        n ≤ overhead k b → a ≤ overhead k b → A ≤ overhead k b →
        m ≤ overhead k b → g ≤ overhead k b → D ≤ overhead k b →
        M ≤ overhead k b * Y^2 → (A^2+1)^g ≤ overhead k b * Y →
        let N := heightLimit n M a A m g D
        ∃ x : B.K, Geometric.choose B N = some x ∧
          (∀ i : Fin (N+1), Geometric.node x i.val ≠ 0) ∧
          Function.Injective (fun i : Fin (N+1) => Geometric.node x i.val) := by
  obtain ⟨j,hj⟩ := heightLimit_uniform k
  filter_upwards [geometric_room j] with q hq
  intro B he b Y n M a A m g D hb hn ha hA hm hg hD hM hY
  exact hq B he _ (hj hb hn ha hA hm hg hD hM hY)
end ECSolve.FineDigits.Signed.Compress
