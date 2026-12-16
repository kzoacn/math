/-
Adapted from Kaiyi Zhang’s binary-dlog project, kzoacn/math commit
c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.
BinaryPT.WithValue.

MIT License

Copyright (c) 2026 Kaiyi Zhang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import ECSolve.TraceCRTProgram

namespace ECSolve.TraceCRT

/-!
# Reusing a computed value

A program can evaluate an expensive table once, pair it with its input
and run the continuation on the pair. In the continuation the table is
available by a single projection, including inside nested loops.
-/

namespace BinaryPT

/-- Evaluate `x` once before running the continuation. Its input
family has the same indices, so facts on the original data still apply. -/
theorem P.withValue {I : Type} {X : I → Tree} {A B : I → Type}
    [∀ i, Pack (A i)] [∀ i, Pack (B i)] {x : ∀ i, A i} {z : ∀ i, B i}
    (hx : P X x)
    (body : ∀ {Y : I → Tree}, Sub X Y id → P Y x → P Y z) :
    P X z := by
  let Y (i : I) := Tree.pair (X i) (encode (x i))
  have hy := P.input Y
  have h : P Y z := body hy.left hy.right
  exact h.pull (σ := id) ((P.input X).treePair hx.raw)

end BinaryPT

end ECSolve.TraceCRT
