/-
Adapted from BinaryPT.FoldArithmetic in Kaiyi Zhang’s binary-dlog project.
Source tree kzoacn/math, commit c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.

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

import ECSolve.TraceCRTLists

/-!
# Sums and products of lists of binary numbers

The width of each partial result is bounded by the width of the input
list plus the width of the identity element. In particular, the numbers
in the list need no bound in value.
-/

namespace ECSolve.Scalar

open ECSolve.TraceCRT.BinaryPT

variable {I : Type} {X : I → Tree}

theorem list_nsum {xs : I → List ℕ} (hxs : P X xs) : P X (fun i => (xs i).sum) := by
  refine hxs.foldr_of_width_le (f := fun _ a b => a + b) (P.const X (0 : ℕ)) ?_ ?_
  · intro J Y σ _ a b ha hb
    exact ha.nadd hb
  · intro i a b
    simp only [width_encode_nat]
    have := size_add_le a b
    omega

theorem list_nprod {xs : I → List ℕ} (hxs : P X xs) : P X (fun i => (xs i).prod) := by
  refine hxs.foldr_of_width_le (f := fun _ a b => a * b) (P.const X (1 : ℕ)) ?_ ?_
  · intro J Y σ _ a b ha hb
    exact ha.nmul hb
  · intro i a b
    simp only [width_encode_nat]
    have := size_mul_le a b
    omega

theorem list_isum {xs : I → List ℤ} (hxs : P X xs) : P X (fun i => (xs i).sum) := by
  refine hxs.foldr_of_width_le (f := fun _ a b => a + b) (P.const X (0 : ℤ)) ?_ ?_
  · intro J Y σ _ a b ha hb
    exact ha.iadd hb
  · intro i a b
    simp only [width_encode_int]
    have h := (Nat.size_le_size (Int.natAbs_add_le a b)).trans (size_add_le _ _)
    have hs := Bool.toNat_le (decide (a + b < 0))
    omega

theorem list_iprod {xs : I → List ℤ} (hxs : P X xs) : P X (fun i => (xs i).prod) := by
  refine hxs.foldr_of_width_le (f := fun _ a b => a * b) (P.const X (1 : ℤ)) ?_ ?_
  · intro J Y σ _ a b ha hb
    exact ha.imul hb
  · intro i a b
    simp only [width_encode_int, Int.natAbs_mul]
    have h := size_mul_le a.natAbs b.natAbs
    have hs := Bool.toNat_le (decide (a * b < 0))
    omega

end ECSolve.Scalar
