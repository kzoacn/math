import ECSolve.GaussJob

/-!
# Verifying each computed rectangle

The closed ellipsoid is searched in the same order as the rational
reduction. At each retained point the tensor polynomial has exactly
the certified Taylor integral. No moment system needs to be solved in
the program. The exterior factors use the actual pivot list.
-/

namespace ECSolve.Gauss.Job
open BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson BinaryEC.Poisson Matrix
open BinaryEC.Smoothing (Plan Indices depth spacing rectangles)

variable {d p B : ℕ} {J : Job d} {R : Measured}

abbrev Final (J : Job d) (c : J.Plans) := FinalBasis J.A J.m J.b c

noncomputable def Valid.env (h : J.Valid p B) (c : J.Plans) :=
  limits h.budget h.symm h.pos h.sides h.small.numerator c

theorem Valid.linear (h : J.Valid p B) (i : Ax d) : QReal (lift J.l i) :=
  (h.small.grid i).rational h.small.denom_pos

theorem Valid.prepare (h : J.Valid p B) (hR : Correct R) (c : J.Plans) :
    Finished (h.env c) (J.trace R c).1 ∧
    ((J.trace R c).2:ℝ) ≤ ((4*J.P+1:ℕ):ℝ) * reductionLimit (Fintype.card (Ax d)) :=
  prepare_spec hR h.budget h.symm h.pos h.sides h.small.numerator c

structure Matches (h : J.Valid p B) (R : Measured) {c : J.Plans} {D : J.Final c}
    (u : Run D) : Prop where
  finished : Finished (h.env c) (J.trace R c).1
  table : D.T = Table.value (J.trace R c).1.table
  roots : D.k = (J.trace R c).1.poles.length
  multiplier : u.C = scalar (J.trace R c).1.poles
  transform : u.F = action (J.trace R c).1.path

theorem Valid.matches (h : J.Valid p B) (hR : Correct R) (c : J.Plans) :
    ∃ (D : J.Final c) (u : Run D), Matches h R u := by
  have hf := (h.prepare hR c).1
  obtain ⟨D,u,hT,hk,hC,hF⟩ := Finished.witness hf
  exact ⟨D,u,hf,hT,hk,hC,hF⟩

namespace Matches

variable {c : J.Plans} {D : J.Final c} {h : J.Valid p B} {u : Run D}
  (hm : Matches h R u) (v : Indices (Ax d))

include hm

theorem states (x : SampleQ d) :
    (J.point (J.trace R c).1 c v x).value =
      u.states J.a (lift J.l) (spacing J.P (Fintype.card (Ax d))) v (liftSample x) := by
  rw [point,params_val _ _ _ _ _ (fun q hq => (hm.finished.good.path q hq).valid),
    Run.states,hm.transform,step,delta_eq _ h.budget.dim]

theorem exponent (y : Ax d → ℤ) (x : SampleQ d) :
    let Δ := spacing J.P (Fintype.card (Ax d))
    Moment.embed (embedPair (J.function (J.trace R c).1 c v y x)) =
      siteExponent D.T (u.states J.a (lift J.l) Δ v)
        (fineAxis Δ c v true) (fineAxis Δ c v false) y (liftSample x) := by
  dsimp only
  rw [Cq.embed,function,integrand_val _ (hm.states v),← hm.table,step,delta_eq _ h.budget.dim]

theorem report :
    SearchReport (J.trace R c).1.table (J.point (J.trace R c).1 c v 0) J.P :=
  search_spec h.budget hm.finished.order hm.finished.stop _

theorem cover (y : Ax d → ℤ) :
    let Δ := spacing J.P (Fintype.card (Ax d))
    y ∈ (J.probes (J.trace R c).1 c v).1 ↔
      ell D.T (u.states J.a (lift J.l) Δ v 0) y ≤ 70^2*(J.P:ℝ) := by
  dsimp only
  have hc := (hm.report v).cover y
  rw [← hm.table,hm.states,liftSample_zero] at hc
  exact hc

theorem certified {v : Indices (Ax d)} (hv : v ∈ rectangles J.P c) (y : Ax d → ℤ)
    (hy : y ∈ (J.probes (J.trace R c).1 c v).1) :
    let Δ := spacing J.P (Fintype.card (Ax d))
    RawCertificate (siteExponent D.T (u.states J.a (lift J.l) Δ v)
      (fineAxis Δ c v true) (fineAxis Δ c v false) y) J.P
      (Cq.value (J.integral (J.trace R c).1 c v y)) := by
  have hr := u.region J.a h.symm h.pos h.linear h.budget hv
  rw [← Cq.embed]
  exact (ECSolve.Integral.eval_certificate (hm.exponent v y) (hr.form y)
    (hr.retained ((hm.cover v y).mp hy))).raw

omit hm in
noncomputable def raw (hm : Matches h R u) (v : ↥(rectangles J.P c)) :
    RawCell u J.a (lift J.l) v :=
  ⟨(J.probes (J.trace R c).1 c v.1).1,
    fun y => Cq.value (J.integral (J.trace R c).1 c v.1 y),
    hm.cover v.1,hm.certified v.2⟩

theorem coefficient (y : Ax d → ℤ) :
    let Δ := spacing J.P (Fintype.card (Ax d))
    ‖outer Δ c J.off u.C * ThetaPoisson.E (angle D.T (u.states J.a (lift J.l) Δ v 0) y)
      - decode (J.P+1) (J.coeff (J.trace R c).1 c v y)‖ ≤
        (2:ℝ)^(-((J.P+1:ℕ):ℝ)) := by
  let t := (J.trace R c).1
  have ha : ∀ z ∈ t.poles, PoleBits J.costHeight z := fun z hz =>
    (hm.finished.good.poles z hz).mono (Nat.le_add_left _ _)
  have hv := factor_valid h.budget (Nat.le_add_right _ _) c ha hm.finished.good.bounds.1
    (J.off + QPoint.angleAt t.table (J.point t c v 0) y)
  rw [exactFactor_eq,← Complex.ofReal_ratCast,QPoint.angle_val,hm.states,
    liftSample_zero,← hm.table,← hm.multiplier] at hv
  exact hv

end Matches

end ECSolve.Gauss.Job
