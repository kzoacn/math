import ECSolve.PaperSpherePrimary
import ECSolve.ColumnsBitsPrepare
import ECSolve.NormalizeInputBits

namespace ECSolve.FineDigits.Sphere.DriverSetup
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT StackVM Normalize
open scoped Columns.Bits

theorem span_program : P CurveInput.word (fun D => bitSpan D.q) :=
  (InputBits.order (InputBits.presentation InputBits.input)).bitSpan

theorem span_small : Small CurveInput.word (fun D => bitSpan D.q) :=
  (InputBits.order (InputBits.presentation InputBits.input)).bitSpan_small

theorem width_program : P CurveInput.word LiftedSearch.width := by
  have d := SizeRate.tunedDim_program 12 1 span_program
  exact (span_program.ceilSqrt.ceilQuot d).nmul d

theorem width_small : Small CurveInput.word LiftedSearch.width := by
  have d := SizeRate.tunedDim_small 12 1 span_small
  exact (span_small.ceilSqrt.ceilQuot _).mul d

theorem radix_program : P CurveInput.word radix := by
  let X := CurveInput.word
  have hp := InputBits.prime (InputBits.presentation InputBits.input)
  have hs : P X (fun D => selector D.presentation.p) :=
    (hp.eq (P.const X 2)).ite (P.const X 3) hp
  have ht : P X (fun D => Admissible.start (bitSpan D.q)) :=
    (P.const X 2).npow ((span_program.ceilQuot span_program.ceilSqrt).ceilQuot (P.const X 2))
      ((span_small.ceilQuot _).ceilQuot _)
  have hu := (((ht.nmul ht).nadd (P.const X 1)).nmod hs).eq (P.const X 0)
  have hv : P X (fun D => parameter D.presentation.p (bitSpan D.q)) := by
    apply (hu.ite (ht.nadd (P.const X 2)) ht).congr
    intro D
    have h : selector D.presentation.p ≠ 2 := by unfold selector; split <;> omega
    simp [parameter,Admissible.choose,h,Nat.dvd_iff_mod_eq_zero,pow_two]
  apply ((hv.nmul hv).nadd (P.const X 1)).congr
  intro D
  rw [radix,square,pow_two]

theorem short_test : P CurveInput.word (fun D => shortOrder (oddInput D).P (LiftedSearch.width D)) :=
  Normalize.Bits.short_program (InputBits.field (InputBits.presentation projected_pt.fst))
    (InputBits.curve projected_pt.fst) (InputBits.base projected_pt.fst) width_program width_small

end ECSolve.FineDigits.Sphere.DriverSetup
