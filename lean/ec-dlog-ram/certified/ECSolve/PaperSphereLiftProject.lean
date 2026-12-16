import ECSolve.PaperUniformizerLiftTable
import ECSolve.PaperQuotientSplitTeichInterp

namespace ECSolve.ShortBox.Teich.RAM
open Primary Polynomial Finset TraceRead
variable (B : Presentation) (N : ℕ)

theorem one_eq : value B N RAM.one = 1 := one_value B N

def project (q : ℕ) : ℕ → Word → Word
  | 0,_ => 0
  | n+1,x => step B q (x 0) (project q n (fun i => x (i+1))) one

theorem project_eq (n : ℕ) (x : Word) :
    value B N (project B (precision B N) n x) = proj B N (polyAt n x) := by
  induction n generalizing x with
  | zero => simp [project,zero_value,polyAt]
  | succ n ih =>
    rw [project,step_value B N rfl,ih,polyAt_succ,map_add,map_mul,one_eq,mul_one]

def subtract (q : ℕ) (x y : Word) := plus B.degree q x (neg B.degree q y)

theorem subtract_eq (x y : Word) :
    value B N (subtract B (precision B N) x y) = value B N x - value B N y := by
  rw [subtract,plus_value B N rfl,neg_value B N rfl,sub_eq_add_neg]

def geometric (q : ℕ) (z : Word) : ℕ → Word
  | 0 => 0
  | n+1 => plus B.degree q one (mul B q z (geometric q z n))

theorem geometric_eq (z : Word) (n : ℕ) :
    value B N (geometric B (precision B N) z n) = ∑ i ∈ range n, value B N z ^ i := by
  induction n with
  | zero => simp [geometric,zero_value]
  | succ n ih =>
    rw [geometric,plus_value B N rfl,mul_value B N rfl,one_eq,ih,sum_range_succ',
      mul_sum,pow_zero,add_comm]
    simp only [pow_succ']

def inverseDifference (q e h : ℕ) (x y : B.K) :=
  let u := liftWord B q e (x-y)⁻¹
  let z := subtract B q one (mul B q u (subtract B q (liftWord B q e x) (liftWord B q e y)))
  mul B q u (geometric B q z (h+1))

theorem inverseDifference_eq (x y : B.K) :
    value B N (inverseDifference B (precision B N) (B.p^height B N) (height B N) x y) =
      differenceInverse B N x y := by
  simp only [inverseDifference,differenceInverse,mul_value B N rfl,geometric_eq,subtract_eq,
    lift_value B N rfl,one_eq]

end ECSolve.ShortBox.Teich.RAM
