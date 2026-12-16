import ECSolve.PaperGramBuildTable

/-! Bound the reciprocal smallest eigenvalue by the trace of the dual
form. The bound is computed from the rational Schur pivots. -/
namespace ECSolve.Gaussian.Gram.RatForm
open BinaryEC.Duplication Finset
variable {r : ℕ}

theorem young {T : Period r} (ht : PositiveImag T) (x y : Vec r) :
    2 * dot y x ≤ sqdist T x + sqdist (inversePeriod T) y := by
  induction r with
  | zero => simp [dot,sqdist]
  | succ r ih =>
    have hp := pivot_pos ht
    let l := coeff T
    let z := shift (rest y) l (-y 0)
    have hh := ih (schur_pos ht) (rest x) z
    have hd : dot y x = (x 0 + dot l (rest x)) * y 0 + dot z (rest x) := by
      unfold z
      rw [shift_dot]
      have he : dot y x = y 0 * x 0 + dot (rest y) (rest x) := Fin.sum_univ_succ _
      rw [he]
      ring
    have hs (a b : ℝ) : 2 * (a*b) ≤ pivot T * a^2 + b^2/pivot T := by
      rw [← sub_le_iff_le_add',le_div_iff₀ hp]
      nlinarith [sq_nonneg (pivot T*a-b)]
    rw [hd,mul_add,pivot_split _ hp,inversePeriod,dual_split,add_add_add_comm]
    exact add_le_add (hs _ _) hh

def axis (i : Fin r) (t : ℝ) : Vec r := fun j => if j = i then t else 0

theorem axis_sq (T : Period r) (i : Fin r) (t : ℝ) :
    sqdist T (axis i t) = (T i i).im*t*t := by
  simp [sqdist,axis,mul_ite]

theorem axis_bound {T : Period r} (ht : PositiveImag T) (x : Vec r) (i : Fin r) :
    x i ^ 2 ≤ (inversePeriod T i i).im * sqdist T x := by
  let v := (inversePeriod T i i).im
  have hp : 0 < v := by
    have he := (poisson ht).1 (axis i 1) (fun h => by simpa [axis] using congrFun h i)
    simpa [v,axis_sq] using he
  have hh := young ht x (axis i (x i / v))
  rw [axis_sq,show dot (axis i (x i / v)) x = x i / v * x i by simp [dot,axis,ite_mul]] at hh
  change 2 * (x i/v*x i) ≤ sqdist T x + v*(x i/v)*(x i/v) at hh
  field_simp at hh
  change _ ≤ v * _
  nlinarith

def bound (A : M r) : ℕ :=
  Nat.clog 2 ⌈∑ i, (dualData A).1 i i⌉₊

theorem bound_spec (A : M r) (ht : PositiveImag (period A)) (x : Vec r) :
    euclidean x ≤ 2^bound A * sqdist (period A) x := by
  refine (sum_le_sum fun i _ => axis_bound ht x i).trans ?_
  rw [← sum_mul,inverse_eq]
  apply mul_le_mul_of_nonneg_right _ (ht.nonneg x)
  simp only [period,Complex.mul_I_im,Complex.ratCast_re]
  let s := ∑ i, (dualData A).1 i i
  have hn : ⌈s⌉₊ ≤ 2^(bound A) := Nat.le_pow_clog (by decide) _
  have hq : s ≤ (2:ℚ)^bound A := (Nat.le_ceil s).trans (by exact_mod_cast hn)
  exact_mod_cast (Rat.cast_le (K := ℝ)).mpr hq

end ECSolve.Gaussian.Gram.RatForm
