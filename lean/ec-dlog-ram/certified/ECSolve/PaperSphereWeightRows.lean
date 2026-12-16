import ECSolve.PaperSphereCRTBounds
import ECSolve.PaperLLLAssembleRate
namespace ECSolve.FineDigits.SphereGrid
open Gaussian.Gram Gaussian.Gram.RatForm Integral Finset ShortBox Lifted
open Signed.Compress Newton.Formula PaperRate TraceCRT.BinaryPT
variable {a m g n ℓ k H B u : ℕ}


theorem gridRow_height (a : ℕ) (c : Coset m g) (i : Grid.Axis m g) :
    (gridRow a c i).Height 2 := by
  have ht : RatBound 2 1 := by constructor <;> decide
  have hc : (c i).toNat ≤ 2^0 := by cases c i <;> decide
  exact ((Aff.Height.coord _).scale ht).add (Aff.Height.const (LLL.rb_nat hc))

theorem digit_height (m g : ℕ) (h : Sphere.radius B a ≤ 2^u) (i : Fin a) :
    (digit a m g B i).Height (u+1) :=
  ((Aff.Height.coord _).add (Aff.Height.const (LLL.rb_neg (LLL.rb_nat h)))).mono (by omega)

theorem index_height (m g : ℕ) (h : Sphere.radius B a ≤ 2^u) (hB : B ≤ 2^u) :
    (indexRow a m g B).Height ((u*a+(u+1+u+1)+1)*a) := by
  refine Aff.Height.sum fun i => ?_
  have hm : RatBound ((B:ℚ)^i.val) (u*a) := by
    rw [← Nat.cast_pow]
    apply LLL.rb_nat
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right (by positivity) i.isLt.le)
  exact ((digit_height m g h i).add (Aff.Height.const (LLL.rb_nat
    ((Nat.div_le_self B 2).trans hB)))).scale hm

theorem rows_height (c : Coset m g) (h : Sphere.radius B a ≤ 2^u) (i j) :
    (rows a B c i j).Height (u+2) := by
  have hg (i) := (gridRow_height a c i).mono (show 2 ≤ u+2 by omega)
  cases i using Fin.cases
  · cases j using Fin.addCases <;> simp only [rows,Fin.cons_zero,Fin.append_left,Fin.append_right]
    · exact (digit_height m g h _).mono (by omega)
    exact Aff.Height.const (LLL.rb_zero _)
  next i =>
    cases i using Fin.cases
    · cases j using Fin.addCases <;> simp only [rows,Fin.cons_succ,Fin.cons_zero,
        Fin.append_left,Fin.append_right]
      · exact Aff.Height.const (LLL.rb_zero _)
      next j =>
        cases j using Fin.addCases <;> simp only [Window.pad,Fin.append_left,Fin.append_right,mem_univ,ite_true]
        · exact hg _
        exact Aff.Height.const (LLL.rb_zero _)
    · cases j using Fin.addCases <;> simp only [rows,Fin.cons_succ,Fin.append_left,Fin.append_right]
      · exact Aff.Height.const (LLL.rb_zero _)
      next j =>
        cases j using Fin.addCases <;> simp only [low,Fin.append_left,Fin.append_right] <;> exact hg _

theorem basis_height (i : Newton.Index n) : (basisQuad i).Height 3 := by
  have ho : RatBound 1 0 := by constructor <;> decide
  have hh : RatBound (1/2) 1 := by constructor <;> decide +kernel
  rcases i with _|i
  · exact (Quad.Height.affine (Aff.Height.const ho)).mono (by decide)
  rcases i with i|⟨i,j⟩
  · exact (Quad.Height.affine (Aff.Height.coord _)).mono (by decide)
  simp only [basisQuad]
  split
  · exact ((Quad.Height.product (Aff.Height.coord i) (Aff.Height.coord i)).add
      ((Quad.Height.affine (Aff.Height.coord i)).scale (LLL.rb_neg ho))).scale hh
  split
  · exact (Quad.Height.product (Aff.Height.coord i) (Aff.Height.coord j)).mono (by decide)
  exact Quad.Height.affine (Aff.Height.const (LLL.rb_zero _))

theorem exponent_height (H : ℕ) (i : Newton.Index n × Bool) :
    (exponentQuad H i).Height (3+(H^2+2)+1) := by
  have ht := Quad.Height.affine (d:=n) (Aff.Height.const
    (LLL.rb_nat (Nat.lt_two_pow_self (n:=H^2+2)).le))
  unfold exponentQuad
  dsimp only
  split
  · exact (basis_height _).add ht
  exact ht.mono (by omega)

theorem phase_height [Fact ℓ.Prime] (H : ℕ) (o : Fin k ≃ SlotsFor a m g)
    (b : SlotsFor a m g → ZMod ℓ) :
    (Signed.Compress.phase H o b).Height ((ℓ+(3+(H^2+2)+1)+1)*k) :=
  Quad.Height.sum fun i => (exponent_height H (o i).2).scale (LLL.rb_nat
    ((SphereCRT.log_le b (o i)).trans Nat.lt_two_pow_self.le))

end ECSolve.FineDigits.SphereGrid
