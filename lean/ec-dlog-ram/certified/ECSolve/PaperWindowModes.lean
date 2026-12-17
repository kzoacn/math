import ECSolve.PaperWindowWave

namespace ECSolve.ShortBox.Window
open Gaussian.Gram.RatForm Finset
variable {d l : ℕ}

structure Modes (d l : ℕ) where
  X : Fin d → Aff l
  Y : Fin d → Aff l
  j : Fin d → Aff l
  k : Fin d → Aff l

namespace Modes
variable (m : Modes d l) (ε D : ℚ) (M : ℕ) (b : Fin d → Bool)

def shifted (i : Fin d) := (m.j i).add (Aff.const (1/2))

def squares : Squares l (d+d) :=
  ⟨Fin.append (fun _ : Fin d => ε) (fun _ : Fin d => 1/D^2),Fin.append m.X m.shifted⟩

def phase := Quad.sum fun i => Quad.product (m.shifted i)
  (((if b i then m.Y i else m.X i).scale (1/D)).add ((m.k i).scale (1/M)))

theorem nonneg (h : 0 ≤ ε) (i : Fin (d+d)) : 0 ≤ (m.squares ε D).weight i := by
  cases i using Fin.addCases <;> simp only [squares,Fin.append_left,Fin.append_right]
  · exact h
  · exact div_nonneg (by norm_num) (sq_nonneg _)

open BinaryEC.Duplication

theorem result (x : BinaryEC.Duplication.Vec l) (j k : Fin d → ℤ)
    (hj : ∀ i, (m.j i).eval x = j i) (hk : ∀ i, (m.k i).eval x = k i) :
    factor ((m.squares ε D).energy x) ((m.phase D M b).eval x) =
    ∏ i, ECIdentity.HalfGrid.damping ε ((m.X i).eval x) *
      Endpoint.integerMode D ((m.X i).eval x) ((m.Y i).eval x) M (b i) (j i) (k i) := by
  rw [Squares.energy,Fin.sum_univ_add,← sum_add_distrib,phase,Quad.eval_sum,factor_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [mode_factor]
  simp only [squares,Fin.append_left,Fin.append_right,Quad.eval_product,
    Aff.eval_add,Aff.eval_scale,shifted,Aff.eval_const,hj,hk,Rat.cast_div,
    Rat.cast_one,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat]
  split <;> congr 1 <;> ring1

end Modes
end ECSolve.ShortBox.Window
