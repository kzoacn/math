import ECSolve.PaperSphereGridSolve

noncomputable section
namespace ECSolve.FineDigits.SphereGrid
open ECIdentity Digits Primary ShortBox Lifted Grid Finset Windows Signed.Compress
open Newton.Formula (Coset)
open scoped Classical
variable {A m g k V B a lo hi J : ℕ}
open Gaussian.Gram Gaussian.Gram.RatForm BinaryEC.Duplication Window

def digit (a m g B : ℕ) (i : Fin a) : Aff (Newton.Formula.axes a m g) :=
  (digitRow a m g i).add (Aff.const (-(Sphere.radius B a:ℚ)))

theorem digit_eq (B : ℕ) (v : Lattice (Newton.Formula.axes a m g)) (i : Fin a) :
    (digit a m g B i).eval (embed v) = (center B (equiv a m g v).1 i:ℝ) := by
  simp [digit,digitRow_eq,center,sub_eq_add_neg]

def indexRow (a m g B : ℕ) : Aff (Newton.Formula.axes a m g) :=
  Aff.sum fun i : Fin a => ((digit a m g B i).add (Aff.const (B/2:ℕ))).scale ((B:ℚ)^i.val)

theorem indexRow_eq (B : ℕ) (v : Lattice (Newton.Formula.axes a m g)) :
    (indexRow a m g B).eval (embed v) = (idx B (equiv a m g v).1:ℝ) := by
  simp [indexRow,idx,Sphere.value,digit_eq,-Int.natCast_ediv,mul_comm]

def augmentRow (B : ℕ) (F : Row (Newton.Formula.axes a m g) k) : Row (Newton.Formula.axes a m g) (k+1) :=
  Fin.cons (indexRow a m g B) F

theorem augmentRow_eq (B : ℕ) (F : Row (Newton.Formula.axes a m g) k) (x : Variables a m g → Fin k → ℤ)
    (hx : ∀ v i, (F i).eval (embed v) = x (equiv a m g v) i) (v : Lattice (Newton.Formula.axes a m g)) (i) :
    (augmentRow B F i).eval (embed v) = (augment B x (equiv a m g v) i:ℝ) := by
  cases i using Fin.cases
  · exact indexRow_eq _ _
  exact hx _ _

def low (a : ℕ) (c : Coset m g) (j : Fin g) : Row (Newton.Formula.axes a m g) (m+m) :=
  Fin.append (fun i => gridRow a c (.inl (j,false,i))) (fun i => gridRow a c (.inl (j,true,i)))

def rows (a B : ℕ) (c : Coset m g) : Fin (g+2) → Row (Newton.Formula.axes a m g) (a+(m+m)) :=
  Fin.cons (Fin.append (digit a m g B) (fun _ => Aff.const 0))
    (Fin.cons (Fin.append (fun _ => Aff.const 0)
      (pad univ (fun i : Fin m => gridRow a c (.inr i))))
      (fun j => Fin.append (fun _ => Aff.const 0) (low a c j)))

theorem rows_eq (B : ℕ) (c : Coset m g) (v : Lattice (Newton.Formula.axes a m g)) (i : Fin (g+2)) :
    normRow (embed v) (rows a B c i) = (norms B c (equiv a m g v) i:ℝ) := by
  let p := inflate c (equiv a m g v).2
  cases i using Fin.cases
  · have hn : 0 ≤ Sphere.energy (center B (equiv a m g v).1) := sum_nonneg fun _ _ => sq_nonneg _
    simp only [rows,normRow,Fin.cons_zero,Fin.sum_univ_add,Fin.append_left,
      Fin.append_right,Aff.eval_const,Rat.cast_zero,digit_eq,norms,SphereGrid.norm]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hn]
    simp [Sphere.energy]
  · rename_i i
    simp only [rows,normRow,Fin.cons_succ,norms]
    rw [Fin.sum_univ_add]
    cases i using Fin.cases
    · simp only [Fin.cons_zero,Fin.append_left,Fin.append_right,Aff.eval_const,Rat.cast_zero,Grid.norms,zero_pow (by decide : 2 ≠ 0),sum_const_zero,zero_add]
      exact pad_eq _ univ _ p.2 (fun i => gridRow_eq v c (.inr i))
    · rename_i j
      have hn : 0 ≤ normSq (p.1 j) := sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      change _ = ((normSq (p.1 j)).toNat:ℝ)
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hn]
      simp only [Fin.cons_succ,Aff.eval_const,Rat.cast_zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero,zero_add,
        low,Fin.sum_univ_add,Fin.append_left,Fin.append_right,gridRow_eq,flat,
        normSq,Int.cast_sum,Int.cast_add,Int.cast_pow,sum_add_distrib]
      rfl

end ECSolve.FineDigits.SphereGrid
