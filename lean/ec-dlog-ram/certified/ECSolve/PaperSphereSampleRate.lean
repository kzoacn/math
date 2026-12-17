import ECSolve.PaperSphereWire
import ECSolve.PaperSphereArithmetic
import ECSolve.PaperSphereCallsWorkNode

namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity Digits PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT Newton.Formula

noncomputable def grid (T : CurveInput) : Meter T := fun j r _ _ J _ =>
  SphereGrid.nodeArithmetic T (word T) j r (Setup.layout (Edge.ordinaryCount (word T) j.val) r) J

theorem grid_budget : ∃ k, ∀ T, Meter.Fits (grid T) k 0 := by
  obtain ⟨k,h⟩ := SphereGrid.node_arithmetic
  refine ⟨k,?_⟩
  intro T j r lo hi J x hn hl hj n
  refine (h T _ j r (Setup.layout _ r) hj).trans (Nat.le_mul_of_pos_right _ ?_)
  unfold PaperRate.windows
  positivity

noncomputable def windowWork (T : CurveInput) : Meter T := fun j r lo hi J b =>
  SphereGrid.nodeWindowWork T (word T) j r (Setup.layout (Edge.ordinaryCount (word T) j.val) r)
    lo hi J b

theorem window_budget : ∃ k s, ∀ T, Meter.Fits (windowWork T) k s := by
  obtain ⟨k,s,h⟩ := SphereGrid.node_window_budget
  exact ⟨k,s,fun T j r _ _ _ b => h T (word T) j r (Setup.layout _ r) b⟩

noncomputable def sampleWork (T : CurveInput) : Meter T := fun j r lo hi J x =>
  grid T j r lo hi J x + windowWork T j r lo hi J x + gaussian T j r lo hi J x

theorem sample_fits : ∃ k s, ∀ T, Meter.Fits (sampleWork T) k s := by
  obtain ⟨a,ha⟩ := grid_budget
  obtain ⟨b,s,hb⟩ := window_budget
  obtain ⟨c,u,hc⟩ := gaussian_budget
  obtain ⟨d,hd⟩ := meter_add ha hb
  obtain ⟨k,hk⟩ := meter_add hd hc
  exact ⟨k,_,hk⟩

noncomputable def samples (T : CurveInput) := metered T (sampleWork T)

theorem sample_budget : ∃ k s, ∀ T, SampleBound T (samples T) k s := by
  obtain ⟨_,s,h⟩ := sample_fits
  obtain ⟨k,hk⟩ := meter_budget h
  exact ⟨k,s,hk⟩

noncomputable def account (T : CurveInput) := withTables T (samples T)

theorem batches_budget : ∃ k s, ∀ T,
    ((DriverSetup.adaptive T (account T)).val.2.map Batch.work).sum ≤
      PaperRate.budget dimension k s (bitSpan T.q) := by
  obtain ⟨a,s,h⟩ := sample_budget
  obtain ⟨k,hk⟩ := exec_budget a s
  refine ⟨k,s,fun T => ?_⟩
  rw [DriverSetup.adaptive_eq,packedAlgorithm_eq]
  exact hk T (samples T) (fun _ => h T)

end ECSolve.FineDigits.Sphere
