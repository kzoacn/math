import ECSolve.PaperSphereLiftMetadata
import ECSolve.PaperSphereLiftCharges
import ECSolve.PaperSphereOutputRate
import ECSolve.PaperSphereRate
namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity Digits ShortBox.Teich PaperRate PaperRate.LiftedSearch
open Signed TraceRead TraceCRT.BinaryPT Finset TraceRead.Dense
attribute [local instance] Pullback.colOrder
variable (D : CurveInput)

theorem finiteFinish_cost (y : Col (width D) → (field D).K) (t : Rows D) (data : Data D)
    (lo hi J setup : ℕ) :
    (finiteFinish D y t data lo hi J setup).cost ≤
      Cubic.work (3*width D-1) (layers D) (setup + outputWork D data lo hi J)
        (2^(3*width D-1)) := by
  unfold finiteFinish outputWork
  dsimp only
  refine (Cubic.finish_spec (Degree.colLayout _) _ _ _ _ le_rfl).2.trans ?_
  simp only [List.map_map,Function.comp_def,List.length_map,Project.branches_length,
    (Degree.colLayout (width D)).length,column_count,le_refl]

def withTables (samples : Accounting D) : Accounting D := fun C T lo hi J =>
  let s := samples C T lo hi J
  ⟨metadataCharge D + tableCharge D T (prepare D C T).val + cacheCharge D T (prepare D C T).val + s.setup,s.nodes⟩

theorem base_cost : ∃ k, ∀ (T : CurveInput) (samples : Accounting T)
    (C : Input T) (u : Fin 2 → ℤ) (lo hi J : ℕ),
    let U := Columns.prepare C (radix T) (width_pos T) u
    (execEval T (withTables T samples) C U lo hi J).2.work ≤
      overhead k (bitSpan T.q)*Y (bitSpan T.q)^12 + (samples C U lo hi J).work := by
  obtain ⟨a,ha⟩ := prepare_budget
  obtain ⟨b,hb⟩ := tableCharge_budget
  obtain ⟨c,hc⟩ := output_budget
  obtain ⟨d,hd⟩ := finish_rate
  obtain ⟨e,he⟩ := cacheCharge_budget
  obtain ⟨f,hf⟩ := metadataCharge_budget
  have h (k : ℕ) : Low (fun _ n => overhead k n) := ⟨k,fun _ _ _ => le_rfl⟩
  obtain ⟨k,hk⟩ := (((((h a).add (h b)).add (h c)).add (h d)).add (h e)).add (h f)
  refine ⟨k,?_⟩
  intro T samples C u lo hi J U
  let n := bitSpan T.q
  have hy : 0 < Y n := pow_pos (Nat.succ_pos _) _
  have hh := Nat.mul_le_mul_right (Y n^12) (hk 0 n (bitSpan_gt_one _))
  dsimp only at hh
  rw [add_mul,add_mul,add_mul,add_mul,add_mul] at hh
  unfold execEval withTables Batch.work
  dsimp only
  refine (Nat.add_le_add_right ((finiteFinish_cost T _ _ _ _ _ _ _).trans (hd T _)) _).trans ?_
  have h₁ := ha T C U
  have h₂ := (hb T C u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide : 6 ≤ 12)))
  have h₃ := (hc T (tables T U (prepare T C U).val) lo hi J).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide : 4 ≤ 12)))
  have h₄ := Nat.mul_le_mul_left (overhead d n) (Nat.pow_le_pow_right hy (by decide : 6 ≤ 12))
  have h₅ := (he T U (prepare T C U).val).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hy (by decide : 2 ≤ 12)))
  have h₆ := (hf T).trans (Nat.le_mul_of_pos_right _ (pow_pos hy 12))
  unfold U n at *
  omega

/-- The remaining charge covers evaluation of the finite field samples,
including all Gaussian calls. Input reduction is charged separately. -/
def SampleBound (samples : Accounting D) (k r : ℕ) :=
  ∀ (C : Input D) (u : Fin 2 → ℤ) (lo hi J : ℕ), lo ≤ 1 → hi ≤ oddModulus D+1 →
    J ≤ radius (radix D) (width D) →
    (samples C (Columns.prepare C (radix D) (width_pos D) u) lo hi J).work ≤
      PaperRate.budget dimension k r (bitSpan D.q)

open scoped Real

theorem exec_budget (k r : ℕ) :
    ∃ b, ∀ (T : CurveInput) (samples : Accounting T), (ready T → SampleBound T samples k r) →
      ((execAlgorithm T (withTables T samples)).2.map Batch.work).sum ≤
        PaperRate.budget dimension b r (bitSpan T.q) := by
  obtain ⟨a,ha⟩ := base_cost
  have h (j : ℕ) : Low (fun _ n => overhead j n) := ⟨j,fun _ _ _ => le_rfl⟩
  obtain ⟨b,hb⟩ := (h a).add (h k)
  obtain ⟨j,hj⟩ := repetitions
  obtain ⟨u,hu⟩ := (h 4).mul ((Low.const 1).add ((h j).mul ((Low.const 3).add (h b))))
  refine ⟨u,fun T samples hs => ?_⟩
  unfold execAlgorithm guarded
  split
  next hr =>
    have hp : PerSphere T (execEval T (withTables T samples))
        (PaperRate.budget dimension b r (bitSpan T.q)) := by
      intro C v lo hi J hl hh hJ
      refine (ha T samples C v lo hi J).trans ?_
      refine (Nat.add_le_add_left (hs hr C v lo hi J hl hh hJ) _).trans ?_
      unfold PaperRate.budget
      dsimp only
      apply le_trans _ (Nat.mul_le_mul_right _ (hb 0 _ (bitSpan_gt_one _)))
      dsimp only
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _
    refine (adaptive_cost (fun _ => execEval_valid T _ hr) hp).trans ?_
    let n := bitSpan T.q
    let X := Y n^6 * PaperRate.windows r (dimension n) n + Y n^12
    have hy : 0 < Y n := pow_pos (Nat.succ_pos _) _
    have hx : 0 < X := Nat.add_pos_right _ (pow_pos hy 12)
    apply le_trans _ (Nat.mul_le_mul_right X (hu 0 n (bitSpan_gt_one _)))
    dsimp only
    rw [mul_assoc (overhead 4 n),add_mul 1,one_mul,mul_assoc (overhead j n),add_mul 3]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add hx (Nat.mul_le_mul (hj T)
      (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hx) _)))
  · simp

theorem exec_rate (k r : ℕ) :
    ∃ t : ℕ → ℕ, Specification.rate t (√12) ∧
      ∀ (T : CurveInput) (samples : Accounting T), (ready T → SampleBound T samples k r) →
        let z := execAlgorithm T (withTables T samples)
        Specification.correctPair T z.1.1 z.1.2 ∧ (z.2.map Batch.work).sum ≤ t T.q := by
  obtain ⟨b,hb⟩ := exec_budget k r
  exact ⟨_,clock_rate b r,fun T s hs => ⟨execAlgorithm_correct T _,hb T s hs⟩⟩

end ECSolve.FineDigits.Sphere
