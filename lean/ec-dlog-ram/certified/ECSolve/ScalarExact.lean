import ECSolve.ScalarEncoding
import ECSolve.GaussSolve

/-!
# Unconditional exact scalar box sums on explicit field presentations

The search for auxiliary primes and generators, the phase program,
integer rounding, coefficient extraction and recovery in the given
field all use finite computations. This file states their combined
correctness. The binary cost analysis is separate.
-/

namespace ECSolve.Scalar.Domain

open ECIdentity ECSolve.Primary

variable {σ β : Type*} {d H L : ℕ} (B : Domain σ d) [Fintype β]

def evaluate (F : Presentation) (H L : ℕ) (b : β → F.K) (p : β → (σ → ℤ) → ℤ) : F.K :=
  B.signed Gauss.solve (encoding F) H L b p

def evaluateNode (F : Presentation) (H L : ℕ) (b : β → F.K) (p : β → (σ → ℤ) → ℤ) : F.K :=
  B.node Gauss.solve (encoding F) H L b p

variable [Fintype σ] [DecidableEq σ]

theorem evaluate_correct (F : Presentation) {b : β → F.K} {p : β → (σ → ℤ) → ℤ}
    (hb : ∀ i, b i ≠ 0) (hp : ∀ i, B.Quadratic (p i))
    (he : ∀ z ∈ B.box, ∑ i, (p i z).natAbs ≤ H) (hw : ∀ i, B.len i ≤ L) :
    B.evaluate F H L b p = ∑ z ∈ B.box, ∏ i, b i ^ p i z :=
  B.signed_correct Gauss.valid (encoding F) hb hp he hw

theorem evaluateNode_correct (F : Presentation) {b : β → F.K} {p : β → (σ → ℤ) → ℤ}
    (hb : ∀ i, b i ≠ 0) (hp : ∀ i, Joint.Poly id 2 (p i))
    (hn : ∀ z ∈ B.box, ∀ i, 0 ≤ p i z)
    (he : ∀ z ∈ B.box, ∑ i, (p i z).toNat ≤ H) (hw : ∀ i, B.len i ≤ L) :
    B.evaluateNode F H L b p = Flatten.Node B.box b p :=
  B.node_correct Gauss.valid (encoding F) hb hp hn he hw

end ECSolve.Scalar.Domain
