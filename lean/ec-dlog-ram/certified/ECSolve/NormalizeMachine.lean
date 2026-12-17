import ECSolve.NormalizeInputBits
import ECSolve.TraceCRTScale

/-!
# Compiling the odd search driver to a binary stack machine

A prefix program can use polynomial work on the scaled input. The stack
machine below constructs the padding itself and produces just the order
and option. The exponent is inherited from the compiled subprograms.
-/

namespace ECSolve.Normalize.Bits
open ECSolve.TraceCRT.BinaryPT StackVM ECSolve.Primary

variable {I : Type} {X : I → Tree} {D : I → CurveInput} {b d m : I → ℕ}
    {make : ∀ i, Chart.Input (D i).K → Driver.Prefixes (D i).K}

abbrev scale (X : I → Tree) (D : I → CurveInput) := scaled X (fun i => (D i).q)

theorem inputOdd_steps (hD : P X D) (hm : P (scale X D) m) (hd : P (scale X D) d)
    (hs : Small (scale X D) d) (hb : ∀ i, Odd (b i))
    (hsize : ∀ i, m i < b i ^ d i) (hodd : ∀ i, Odd (m i))
    (hc : ∀ i, (m i : (D i).K) ≠ 0) (hP : ∀ i, m i • (D i).P = 0)
    (ok : ∀ i, Computes (make i) (hsize i)) (impl : Callback (scale X D) d m make) :
    ∃ M : Machine, ∃ e : ℕ, ∀ i,
      M.step^[((X i).width + scaleBudget (D i).q + 5)^e] (some M.start, io (X i).bits []) =
        (none, io (encode (inputOdd (D i) (m i))).bits []) := by
  have hp := inputOdd_program (hD.scaled (fun i => (D i).q)) hm hd hs hb hsize hodd hc hP ok impl
  exact hp.unpad_steps (InputBits.order (InputBits.presentation hD)).scaleBudget

end ECSolve.Normalize.Bits
