import ECSolve.PaperWindowRows

namespace ECSolve.ShortBox.Window
open Gaussian.Gram.RatForm Finset
variable {l m h : ℕ} (a : Fin h → Damping.Axis) (R : Fin h → Row l m)

def rowSquares (s : ℕ) : Squares l (h*m) :=
  ⟨fun j => (s:ℚ)/(a (finProdFinEquiv.symm j).1).width,
    fun j => R (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2⟩

def rowPhase (i : Damping.Frequency a) : Quad l :=
  Quad.sum fun j => (Quad.sum fun k => Quad.product (R j k) (R j k)).scale
    (((i j).val:ℚ)/(a j).period h)

theorem row_nonneg (s : ℕ) (j : Fin (h*m)) : 0 ≤ (rowSquares a R s).weight j :=
  div_nonneg (by positivity) (by positivity)

variable (v : BinaryEC.Duplication.Vec l) (u : Fin h → ℕ)
    (hu : ∀ j, normRow v (R j) = u j)

include hu in
theorem energy_eq (s : ℕ) :
    (rowSquares a R s).energy v = s * Damping.energy a u := by
  rw [Squares.energy,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp only [rowSquares,Equiv.symm_apply_apply,Rat.cast_div,Rat.cast_natCast]
  rw [Damping.energy,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum,Damping.Axis.ratio,← hu j,normRow]
  ring

include hu in
theorem row_phase_eq (i : Damping.Frequency a) :
    (rowPhase a R i).eval v = phaseArg a i u := by
  simp only [rowPhase,Quad.eval_sum,Quad.eval_scale,Quad.eval_product,
    Rat.cast_div,Rat.cast_natCast,phaseArg]
  refine sum_congr rfl fun j _ => ?_
  rw [← hu j,normRow]
  simp only [sq]
  ring

variable {n : ℕ}

def fullRows (t : Tree m n) (e : ℕ) (x y : Row l m) (z : Path l m n) :
    Fin (count n+1) → Row l (m+m) :=
  Fin.cons (pad univ x) (rows t e y z)

theorem fullRows_eq (t : Tree m n) (e : ℕ) (x y : Row l m) (z : Path l m n)
    (f : Vec m → Vec m) (p : Variables m n)
    (hx : ∀ i, (x i).eval v = p.1 i) (hy : ∀ i, (y i).eval v = f p.1 i)
    (ha : ∀ j i, ((z j).1 i).eval v = (p.2 j).1 i)
    (hb : ∀ j i, ((z j).2 i).eval v = (p.2 j).2 i) (i : Fin (count n+1)) :
    normRow v (fullRows t e x y z i) = (indices t e f p i:ℝ) := by
  cases i using Fin.cases
  · exact pad_eq v univ x p.1 hx
  · exact rows_eq v t e y z _ _ hy ha hb _

end ECSolve.ShortBox.Window
