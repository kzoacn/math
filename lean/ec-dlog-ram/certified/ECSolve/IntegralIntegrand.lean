import ECSolve.IntegralPath
import ECSolve.IntegralPlan

/-!
# Executing the real Gaussian integrand in the binary model

The program forms both the reference state and the rational sample
state from the initial table and the recorded integer moves. Integration
uses the computed rational function directly.
-/

namespace ECSolve.Integral.Program

open ECSolve.Gauss ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open BinaryEC.Smoothing (Tag Plan Indices)
open BinaryEC.ThetaPoisson (codes)

variable {I : Type} {X : I → Tree} {d B m Δ : I → ℕ}
    {K : ∀ i, Ax (d i) → ℕ} {c : ∀ i, Plan (K i)}
    {v : ∀ i, Indices (Ax (d i))} {x : ∀ i, SampleQ (d i)}
    {a y : ∀ i, Ax (d i) → ℤ} {b : ∀ i, Ax (d i) → ℕ}
    {l : ∀ i, Ax (d i) → ℚ} {A : ∀ i, ZMat (d i)}
    {T : ∀ i, Table (d i)} {path : ∀ i, List (Move (d i))}

theorem stretch_program {z : I → ℚ} (hΔ : P X Δ) (hm : P X m) (hz : P X z) :
    P X (fun i => stretchQ (Δ i) (m i) (z i)) :=
  (hΔ.qnat.qmul (hm.qnat.qsub (P.const X (1 : ℚ)))).qadd (hΔ.qnat.qmul hz)

theorem sign_program {e : I → Bool} (he : P X e) : P X (fun i => signZ (e i)) :=
  he.bite (P.const X (1 : ℤ)) (P.const X (-1 : ℤ))

theorem fine_program (hΔ : P X Δ) (hc : P X c) (hv : P X v) (hx : P X x)
    (e : Bool) {j : ∀ i, Ax (d i)} (hj : P X j) :
    P X (fun i => fineQ (Δ i) (c i) (v i) e (x i) (j i)) := by
  have hu := hj.pair (P.const X e)
  exact (plan_entry hc hj).isSome.bite
    (stretch_program hΔ (doubled_entry hv hu) (doubled_entry hx hu)) (P.const X (0 : ℚ))

theorem gaussian_program (hd : P X d) (hs : Small X d)
    (hΔ : P X Δ) (hc : P X c) (hv : P X v) (hx : P X x) :
    P X (fun i => gaussianQ (Δ i) (c i) (v i) (x i)) := by
  unfold gaussianQ
  refine P.qdiv (axis_sum hd hs ?_) (P.const X (3 : ℚ))
  intro J Y σ he j hj
  have hu (e : Bool) := fine_program (hΔ.pull he) (hc.pull he) (hv.pull he) (hx.pull he) e hj
  exact ((hu true).qadd (hu false)).qpow (P.const Y 2) (Small.const Y 2)

theorem zero_sample (hd : P X d) (hs : Small X d) :
    P X (fun i => (0 : SampleQ (d i))) := by
  refine doubled_vec hd hs ?_
  intro J Y σ _ j _
  exact P.const Y (0 : ℚ)

theorem centers_program (hd : P X d) (hs : Small X d)
    (hB : Small X B) (hK : ∀ i j, K i j ≤ B i)
    (ha : P X a) (hb : P X b) (hΔ : P X Δ) (hc : P X c) (hv : P X v) (hx : P X x) :
    P X (fun i => centersQ (a i) (b i) (Δ i) (c i) (v i) (x i)) := by
  refine axis_vec hd hs ?_
  intro J Y σ he j hj
  have hu := hj.pair (P.const Y true)
  have hm := (axis_entries ha he hj).qint.qadd (P.const Y (1/2 : ℚ))
  have hw := (axis_entries hb he hj).qnat
  have hz := doubled_entries hx he hu
  have hl := stretch_program (hΔ.pull he) (doubled_entries hv he hu) hz
  apply (plan_entry (hc.pull he) hj).optionCases
  · intro L Z τ ht hn
    apply ((hm.qadd (hw.qmul hz)).pull ht).congr
    intro t
    simp only [centersQ, hn t]
  · intro L Z τ ht tag htag hp
    have hk : Small Z (fun t => (tag t).1.val+1) :=
      (hB.pull (he.trans ht)).mono fun t => (tag t).1.isLt.trans_le (hK _ _)
    have ho := hp.snd.fst.bite (hm.pull ht) ((hm.qadd hw).pull ht)
    have hs' := (sign_program hp.snd.snd).qint
    have hwidth := (hw.pull ht).qdiv ((P.const Z (2 : ℚ)).qpow hp.fst.finVal.succ hk)
    apply (ho.qadd ((hs'.qmul hwidth).qmul (hl.pull ht))).congr
    intro t
    simp only [centersQ, htag t]

theorem params_program (hd : P X d) (hs : Small X d)
    (hB : Small X B) (hK : ∀ i j, K i j ≤ B i)
    (hA : P X A) (hm : P X m) (ha : P X a) (hb : P X b) (hl : P X l)
    (hpath : P X path) (hΔ : P X Δ) (hc : P X c) (hv : P X v) (hx : P X x) :
    P X (fun i => params (A i) (m i) (a i) (b i) (l i) (path i)
      (Δ i) (c i) (v i) (x i)) :=
  push_program hd hs hpath (point_start hd hs
    (first_program hd hs hA hm hb (codes_program hd hs hB hK hc)) hl
    (centers_program hd hs hB hK ha hb hΔ hc hv hx))

theorem integrand_program (hd : P X d) (hs : Small X d)
    {p : ∀ i, SampleQ (d i) → QPoint (d i)}
    (hT : P X T) (hΔ : P X Δ) (hc : P X c) (hv : P X v) (hy : P X y) (hx : P X x)
    (h₀ : P X (fun i => p i 0)) (hp : P X (fun i => p i (x i))) :
    P X (fun i => integrand (T i) (p i) (Δ i) (c i) (v i) (y i) (x i)) :=
  point_exponent hd hs hT h₀ hp hy (gaussian_program hd hs hΔ hc hv hx)

theorem integrand_oracle (hd : P X d) (hs : Small X d)
    (hB : Small X B) (hK : ∀ i j, K i j ≤ B i)
    (hT : P X T) (hA : P X A) (hm : P X m) (ha : P X a) (hb : P X b) (hl : P X l)
    (hpath : P X path) (hΔ : P X Δ) (hc : P X c) (hv : P X v) (hy : P X y) :
    RationalOracle X (fun i => integrand (T i)
      (params (A i) (m i) (a i) (b i) (l i) (path i) (Δ i) (c i) (v i))
      (Δ i) (c i) (v i) (y i)) := by
  have h₀ := params_program hd hs hB hK hA hm ha hb hl hpath hΔ hc hv (zero_sample hd hs)
  intro J Y σ he x' hx'
  have hd' := hd.pull he
  have hs' := hs.pull he
  have hξ : P Y x' := doubled_vec hd' hs' hx'
  have hp := params_program hd' hs' (hB.pull he) (fun t j => hK (σ t) j)
    (hA.pull he) (hm.pull he) (ha.pull he) (hb.pull he) (hl.pull he) (hpath.pull he)
    (hΔ.pull he) (hc.pull he) (hv.pull he) hξ
  exact point_exponent hd' hs' (hT.pull he) (h₀.pull he) hp (hy.pull he)
    (gaussian_program hd' hs' (hΔ.pull he) (hc.pull he) (hv.pull he) hξ)

theorem integral_program (hd : P X d) (hs : Small X d)
    (hB : Small X B) (hK : ∀ i j, K i j ≤ B i)
    (hT : P X T) (hA : P X A) (hm : P X m) (ha : P X a) (hb : P X b) (hl : P X l)
    (hpath : P X path) (hΔ : P X Δ) (hc : P X c) (hv : P X v) (hy : P X y)
    {n : I → ℕ} (hn : P X n) (hn' : Small X n)
    (hv' : Small X (fun i => axisVisits (d i) (n i))) :
    P X (fun i => eval (n i) (integrand (T i)
      (params (A i) (m i) (a i) (b i) (l i) (path i) (Δ i) (c i) (v i))
      (Δ i) (c i) (v i) (y i))) :=
  eval_axis_program hd hs hn hn' hv'
    (integrand_oracle hd hs hB hK hT hA hm ha hb hl hpath hΔ hc hv hy)

end ECSolve.Integral.Program
