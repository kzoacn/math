import ECSolve.GaussLoop
import ECSolve.GaussScalars
import ECSolve.IntegralIntegrand

/-! # Binary program for one lattice contribution -/

namespace ECSolve.Gauss.Program
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open ECSolve.Integral.Program (plan_entry point_angle params_program zero_sample integral_program)
open BinaryEC.Smoothing (Plan Tag Indices)

variable {I : Type} {X : I → Tree} {d n : I → ℕ} {s : I → Bool} {x : ∀ i, Tag (n i)}

theorem sign (hs : P X s) : P X (fun i => signZ (s i)) :=
  hs.bite (P.const X (1:ℤ)) (P.const X (-1:ℤ))

theorem polarity_program (hx : P X x) : P X (fun i => polarity (x i)) := by
  apply hx.optionCases
  · intro L Y σ _ hz
    exact (P.const Y (1:ℤ)).congr fun j => by rw [hz]; rfl
  · intro L Y σ _ a ha hu
    exact ((sign hu.snd.fst).imul (sign hu.snd.snd)).congr fun j => by rw [ha]; rfl

theorem activity {K : ∀ i, Ax (d i) → ℕ} {c : ∀ i, Plan (K i)}
    (hd : P X d) (hs : Small X d) (hc : P X c) :
    P X (fun i => activeCount (c i)) := by
  apply (nsumAx hd hs (f:=fun i j => if (c i j).isSome then 1 else 0) ?_).congr
  · intro i
    simp [activeCount]
  · intro L Y σ he j hj
    exact (plan_entry (hc.pull he) hj).isSome.bite (P.const Y 1) (P.const Y 0)

variable {J : ∀ i, Job (d i)} {c : ∀ i, (J i).Plans}
  {t : ∀ i, Trace (d i)} {v : ∀ i, Indices (Ax (d i))} {y : ∀ i, Ax (d i) → ℤ}

theorem active_small (h : Prepared X J) (c : ∀ i, (J i).Plans) :
    Small X (fun i => activeCount (c i)) :=
  h.rank.bound.mono fun _ => activeCount_le _

theorem amplitude_program (h : Prepared X J) (hc : P X c) :
    P X (fun i => amplitude (J i).step (c i)) := by
  have hu : P X (fun i => ∏ j, polarity (c i j)) := by
    refine iprodAx h.dim h.scale.rank_small ?_
    intro L Y σ he j hj
    exact polarity_program (plan_entry (hc.pull he) hj)
  have hs := (step_program h).intCast.ipow (P.const X 2) (Small.const X 2)
  exact hu.imul (hs.ipow (activity h.dim h.scale.rank_small hc) (active_small h c))

theorem reference (h : Prepared X J) (ht : P X t) (hc : P X c) (hv : P X v) :
    P X (fun i => (J i).point (t i) (c i) (v i) 0) :=
  params_program h.dim h.scale.rank_small h.scale.work_small h.level h.A h.m h.a h.b h.l
    (trace_path ht) (step_program h) hc hv (zero_sample h.dim h.scale.rank_small)

theorem coefficient (h : Prepared X J) (ht : P X t) (hc : P X c) (hv : P X v) (hy : P X y) :
    P X (fun i => (J i).coeff (t i) (c i) (v i) (y i)) := by
  have hh := reference h ht hc hv
  have hp := h.off.qadd (point_angle h.dim h.scale.rank_small (trace_table ht) hh hy)
  have hz := product_program h.accuracy.prog h.accuracy.bound (amplitude_program h hc)
    (activity h.dim h.scale.rank_small hc) (active_small h c) (phase_fraction hp) (trace_poles ht)
  exact factor_code h.precision h.scale.work_small hz

theorem quadrature (h : Prepared X J) (ht : P X t) (hc : P X c) (hv : P X v) (hy : P X y) :
    P X (fun i => (J i).integral (t i) (c i) (v i) (y i)) :=
  integral_program h.dim h.scale.rank_small h.scale.work_small h.level
    (trace_table ht) h.A h.m h.a h.b h.l (trace_path ht) (step_program h) hc hv hy
    h.precision h.scale.work_small h.scale.grid

theorem site (h : Prepared X J) (ht : P X t) (hc : P X c) (hv : P X v) (hy : P X y) :
    P X (fun i => Cq.term ((J i).coeff (t i) (c i) (v i) (y i))
      ((J i).integral (t i) (c i) (v i) (y i))) :=
  term_code (coefficient h ht hc hv hy) (quadrature h ht hc hv hy)

end ECSolve.Gauss.Program
