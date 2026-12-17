import ECSolve.CountDensePTBase
import ECSolve.TraceReadDensePT

/-!
# Uniform polynomial-time generation of the torsion denominator
-/

namespace ECSolve.Count

open WeierstrassCurve ECSolve.TraceCRT.BinaryPT

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {W : ∀ i, Affine (K i)} {ℓ : I → ℕ}

namespace Recurrence

variable {a d : ∀ i, Row (K i)}

theorem top_pt (hk : PField X K) (hw : P X W) (ha : P X a) :
    P X (fun i => (top (W i) (a i)).val) := by
  have ht := hk.zero.cons hk.one.singleton
  have hu := hk.traceMul ha.fst ht
  have hv := hk.traceAdd ha.fst (hk.traceMul ha.snd ht)
  have hr := hk.traceSub (hk.traceMul hu hu)
    (hk.traceMul (hk.traceMul (pt_b₄ hk hw).singleton hu) ha.snd)
  have hs := hk.traceSub hr
    (hk.traceMul (hk.traceMul (pt_b₆ hk hw).singleton hv) ha.snd)
  exact hk.traceSub hs (hk.traceMul (pt_b₈ hk hw).singleton (hk.traceMul ha.snd ha.snd))

theorem mid_pt (hk : PField X K) (hw : P X W) (ha : P X a) :
    P X (fun i => (mid (W i) (a i)).val) := by
  have ht := hk.zero.cons hk.one.singleton
  have hu := hk.traceMul ha.fst ht
  have hv := hk.traceAdd ha.fst (hk.traceMul ha.snd ht)
  have hr := hk.traceAdd (hk.traceMul (hk.traceMul (pt_two hk).singleton hu) hv)
    (hk.traceMul (hk.traceMul (pt_b₂ hk hw).singleton hu) ha.snd)
  have hs := hk.traceAdd hr
    (hk.traceMul (hk.traceMul (pt_b₄ hk hw).singleton hv) ha.snd)
  exact hk.traceAdd hs (hk.traceMul (pt_b₆ hk hw).singleton (hk.traceMul ha.snd ha.snd))

variable [∀ i, DecidableEq (K i)]

theorem step_pt (hk : PField X K) (hw : P X W) (ha : P X a) (hd : P X d) :
    P X (fun i => (step (W i) (a i) (d i)).val) := by
  have hu := hk.traceTrim (hk.traceDiv (top_pt hk hw ha) hd.fst)
  have hr := hk.traceSub (mid_pt hk hw ha) (hk.traceMul hd.snd hu)
  exact hu.pair (hk.traceTrim (hk.traceDiv hr hd.fst))

theorem loop_pt (hk : PField X K) (hw : P X W) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (hl : P X ℓ) (hs : Small X ℓ) :
    P X (fun i => (loop (W i) (ℓ i)).val) := by
  refine hl.loop hs (fun i j => (loop (W i) j).val) (width_loop hk hΔ hs) (start_pt hk) ?_
  intro J Y σ hσ j _ _ hu
  exact hu.snd.pair (step_pt (hk.pull hσ) (hw.pull hσ) hu.snd hu.fst)

end Recurrence

theorem torsionDense_pt [∀ i, DecidableEq (K i)]
    (hk : PField X K) (hw : P X W) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (hl : P X ℓ) (hs : Small X ℓ) :
    P X (fun i => (torsionDense (W i) (ℓ i)).val) :=
  (Recurrence.loop_pt hk hw hΔ hl hs).fst.snd

end ECSolve.Count
