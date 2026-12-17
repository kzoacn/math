import ECSolve.GaussArithmetic
import ECSolve.GaussPowers
import ECSolve.IntegralAxisPack
import ECSolve.ScalarPhaseCost

/-! # Compiling the padded box input and its precision parameters -/

namespace ECSolve.Gauss.Program
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.Scalar
open ECSolve.Integral.Program (axis_matrix axis_vec axis_entries)
open BinaryEC.ThetaBox

variable {I L : Type} {X : I → Tree} {Y : L → Tree} {σ : L → I}
  {d b : I → ℕ} {S : ∀ i, Phase (d i)} {J : ∀ i, Job (d i)}

structure Prepared (X : I → Tree) {d : I → ℕ} (J : ∀ i, Job (d i)) : Prop where
  dim : P X d
  scale : Scale X d (fun i => (J i).P)
  A : P X (fun i => (J i).A)
  m : P X (fun i => (J i).m)
  a : P X (fun i => (J i).a)
  b : P X (fun i => (J i).b)
  l : P X (fun i => (J i).l)
  off : P X (fun i => (J i).off)
  precision : P X (fun i => (J i).P)
  height : P X (fun i => (J i).I)
  small : Small X (fun i => (J i).I)
  valid : ∀ i, ∃ p B, (J i).Valid p B

theorem Prepared.pull (h : Prepared X J) (e : BinaryPT.Sub X Y σ) :
    Prepared Y (fun i => J (σ i)) where
  dim := h.dim.pull e
  scale := h.scale.pull e
  A := h.A.pull e
  m := h.m.pull e
  a := h.a.pull e
  b := h.b.pull e
  l := h.l.pull e
  off := h.off.pull e
  precision := h.precision.pull e
  height := h.height.pull e
  small := h.small.pull e
  valid i := h.valid (σ i)

theorem nonempty_program (h : PPhase X S) :
    P X (fun i => decide (∀ j, 0 < (S i).len j)) := by
  refine allFin h.dim h.dsmall ?_
  intro L Y σ he j hj
  exact (P.const Y 0).nlt (h.len he hj)

theorem mass_program (h : PPhase X S) : P X (fun i => mass (S i)) := by
  have hr : PF X (fun i => rowMass (S i)) := by
    intro L Y σ he j hj
    have hu := (h.lo he hj).natAbs.nadd (h.linear he hj).natAbs
    refine hu.nadd (nsum (h.dim.pull he) (h.dsmall.pull he)
      (f:=fun i k => ((S (σ i)).Q (j i) k).natAbs) ?_)
    intro L' Y' τ ht k hk
    exact (h.quadratic (he.trans ht) (hj.pull ht) hk).natAbs
  exact (((P.const X 1).nadd h.modulus).nadd h.constant.natAbs).nadd
    (nsum h.dim h.dsmall hr)

theorem working_program (h : PPhase X S) (hb : P X b) :
    P X (fun i => working (S i) (b i)) := by
  have hB := (P.const X 2).nadd (nsum h.dim h.dsmall (f:=fun i => (S i).len) h.len)
  have h₀ := hB.nadd (P.const X 2)
  have h₁ := h.modulus.nadd (P.const X 2)
  have h₂ := h.dim.succ.nadd (P.const X 2)
  have hw := (((h₀.nmul h₁).nmul (P.const X 3)).nmul h₂).clog_two
  exact (P.const X 100).nmul (((P.const X 1).nadd hb.succ).succ.nadd (h.dim.succ.nmul hw))

theorem lower_program (h : PPhase X S) : P X (fun i => lower (S i)) := by
  refine axis_vec h.dim h.dsmall ?_
  intro L Y σ he j hj
  apply hj.sumCases
  · intro T Z τ _ i hr _
    exact (P.const Z (-1:ℤ)).congr fun t => by rw [hr t]; rfl
  · intro T Z τ ht i hr hi
    exact ((h.lo (he.trans ht) hi).isub (P.const Z 1)).congr fun t => by rw [hr t]; rfl

theorem widths_program (h : PPhase X S) : P X (fun i => widths (S i)) := by
  refine axis_vec h.dim h.dsmall ?_
  intro L Y σ he j hj
  apply hj.sumCases
  · intro T Z τ _ i hr _
    exact (P.const Z 1).congr fun t => by rw [hr t]; rfl
  · intro T Z τ ht i hr hi
    exact (h.len (he.trans ht) hi).congr fun t => by rw [hr t]; rfl

theorem linear_program (h : PPhase X S) : P X (fun i => linear (S i)) := by
  refine axis_vec h.dim h.dsmall ?_
  intro L Y σ he j hj
  apply hj.sumCases
  · intro T Z τ _ i hr _
    exact (P.const Z (0:ℚ)).congr fun t => by rw [hr t]; rfl
  · intro T Z τ ht i hr hi
    exact ((h.linear (he.trans ht) hi).qint.qdiv
      (h.modulus.pull (he.trans ht)).qnat).congr fun t => by rw [hr t]; rfl

theorem matrix_program (h : PPhase X S) : P X (fun i => numerator (S i)) := by
  refine axis_matrix h.dim h.dsmall ?_
  intro L Y σ he i j hi hj
  apply hi.sumCases
  · intro T Z τ _ a ha _
    apply (P.const Z (0:ℤ)).congr
    intro t
    rw [ha]
    cases j (τ t) <;> rfl
  · intro T Z τ ht a ha hu
    apply (hj.pull ht).sumCases
    · intro T' Z' τ' _ b hb _
      exact (P.const Z' (0:ℤ)).congr fun t => by rw [ha,hb]; rfl
    · intro T' Z' τ' ht' b hb hv
      have hp := he.trans (ht.trans ht')
      exact ((h.quadratic hp (hu.pull ht') hv).iadd
        (h.quadratic hp hv (hu.pull ht'))).congr fun t => by rw [ha,hb]; rfl

theorem prepared (h : PPhase X S) (hb : P X b)
    (hs : Scale X d (fun i => working (S i) (b i)))
    (hm : ∀ i, 0 < (S i).m) (hn : ∀ i j, 0 < (S i).len j) :
    Prepared X (fun i => job (S i) (b i)) := by
  have ht := (mass_program h).nadd (mass_program h)
  exact ⟨h.dim,hs,matrix_program h,h.modulus,lower_program h,widths_program h,linear_program h,
    h.constant.qint.qdiv h.modulus.qnat,working_program h hb,ht.clog_two,ht.small_clog_two,
    fun i => ⟨_,_,job_valid (S i) (b i) (hm i) (hn i)⟩⟩

theorem step_program (h : Prepared X J) : P X (fun i => (J i).step) :=
  (h.precision.ndiv (axis_count h.dim)).nsqrt

theorem depth_program (h : Prepared X J) :
    P X (fun i => BinaryEC.Smoothing.depth (J i).P (J i).b) := by
  have hr := ((h.precision.eq (P.const X 0)).ite (P.const X 0)
    ((h.precision.nsub (P.const X 1)).nsqrt.succ))
  refine axis_vec h.dim h.scale.rank_small ?_
  intro L Y σ he j hj
  have hv := (((P.const X 4).nmul hr).pull he).nmul (axis_entries h.b he hj)
  apply hv.clog_two.congr
  intro t
  simp only [BinaryEC.Smoothing.depth,BinaryEC.Smoothing.levels,← ceilRoot_eq]
  rfl

end ECSolve.Gauss.Program
