import ECSolve.IntegralRatList
import Mathlib.Data.Matrix.Basic

/-!
# Uniform binary programs for integer and rational matrix products

The contracted index is a variable-size finite interval. Only its own
size must be polynomially bounded. The output is available entrywise,
so the outer index types need no size bound.
-/

namespace ECSolve.Det

open TraceCRT.BinaryPT

variable {I : Type} {X : I → Tree} {r : I → ℕ}
    {A B : I → Type} [∀ i, Pack (A i)] [∀ i, Pack (B i)]

theorem small_rank (hs : Small X (fun i => (r i + 2)^(r i + 1))) :
    Small X r := by
  apply hs.mono
  intro i
  rw [pow_succ]
  exact (Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem small_visits (hs : Small X (fun i => (r i + 2)^(r i + 1))) :
    Small X (fun i => r i ^ r i) := by
  apply hs.mono
  intro i
  exact (Nat.pow_le_pow_left (Nat.le_add_right _ 2) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))

theorem isumFin (hr : P X r) (hs : Small X r) {f : ∀ i, Fin (r i) → ℤ}
    (hf : PF X f) : P X (fun i => ∑ j, f i j) := by
  have h := hr.qsumFin hs (f := fun i j => (f i j : ℚ))
    (fun {_ _ _} he {_} hj => (hf he hj).qint)
  exact h.qnum.congr fun i => by rw [← Int.cast_sum, Rat.num_intCast]

theorem iprodFin (hr : P X r) (hs : Small X r) {f : ∀ i, Fin (r i) → ℤ}
    (hf : PF X f) : P X (fun i => ∏ j, f i j) := by
  have h := hr.qprodFin hs (f := fun i j => (f i j : ℚ))
    (fun {_ _ _} he {_} hj => (hf he hj).qint)
  exact h.qnum.congr fun i => by rw [← Int.cast_prod, Rat.num_intCast]

theorem imul {M : ∀ i, Matrix (A i) (Fin (r i)) ℤ} {N : ∀ i, Matrix (Fin (r i)) (B i) ℤ}
    (hr : P X r) (hs : Small X r)
    (hM : PF₂ X (fun i x y => M i x y)) (hN : PF₂ X (fun i x y => N i x y)) :
    PF₂ X (fun i x y => (M i * N i) x y) := by
  intro J Y σ he x y hx hy
  simp only [Matrix.mul_apply]
  refine isumFin (hr.pull he) (hs.pull he) ?_
  intro L Z τ ht j hj
  exact (hM (he.trans ht) (hx.pull ht) hj).imul (hN (he.trans ht) hj (hy.pull ht))

theorem qmul {M : ∀ i, Matrix (A i) (Fin (r i)) ℚ} {N : ∀ i, Matrix (Fin (r i)) (B i) ℚ}
    (hr : P X r) (hs : Small X r)
    (hM : PF₂ X (fun i x y => M i x y)) (hN : PF₂ X (fun i x y => N i x y)) :
    PF₂ X (fun i x y => (M i * N i) x y) := by
  intro J Y σ he x y hx hy
  simp only [Matrix.mul_apply]
  refine (hr.pull he).qsumFin (hs.pull he) ?_
  intro L Z τ ht j hj
  exact (hM (he.trans ht) (hx.pull ht) hj).qmul (hN (he.trans ht) hj (hy.pull ht))

end ECSolve.Det
