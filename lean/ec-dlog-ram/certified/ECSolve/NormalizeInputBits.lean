import ECSolve.NormalizeInput
import ECSolve.NormalizeSearchBits

/-!
# Uniform odd search on the explicit finite-field encoding

The final projection erases the access log. Hence any radix and any
correct prefix callback produce exactly the same two binary outputs.
-/

namespace ECSolve.Normalize.Bits
open ECSolve.TraceCRT.BinaryPT ECSolve.Primary

variable {I : Type} {X : I → Tree} {D : I → CurveInput} {b d m : I → ℕ}
    {make : ∀ i, Chart.Input (D i).K → Driver.Prefixes (D i).K}

theorem pair_program {z : I → Normalize.Result} (h : P X z) :
    P X (fun i => (z i).pair) :=
  (result_fields h).fst.pair (result_fields h).snd.fst

theorem inputOdd_program (hD : P X D) (hm : P X m) (hd : P X d) (hs : Small X d)
    (hb : ∀ i, Odd (b i)) (hsize : ∀ i, m i < b i ^ d i) (hodd : ∀ i, Odd (m i))
    (hc : ∀ i, (m i : (D i).K) ≠ 0) (hP : ∀ i, m i • (D i).P = 0)
    (ok : ∀ i, Computes (make i) (hsize i)) (impl : Callback X d m make) :
    P X (fun i => inputOdd (D i) (m i)) := by
  have h := search_program (make := make) (InputBits.field (InputBits.presentation hD))
    (InputBits.curve hD) (InputBits.base hD) (InputBits.target hD) hd hs hm
    (fun i => (D i).smooth) hb hsize hodd hc hP ok impl
  exact (pair_program h).congr fun i =>
    inputOdd_of_search (D i) (hb i) (hsize i) (hodd i) (hc i) (hP i) (ok i)

end ECSolve.Normalize.Bits
