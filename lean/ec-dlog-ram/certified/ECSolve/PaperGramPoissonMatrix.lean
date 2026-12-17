import ECSolve.PaperGramPoissonStep
import ECSolve.PaperGramPoissonKernel

noncomputable section
namespace ECSolve.Gaussian.Gram
open BinaryEC.Duplication Finset
variable {d : ℕ}

def pivot (T : Period (d+1)) := (T 0 0).im

def coeff (T : Period (d+1)) : Vec d := fun i =>
  ((T 0 i.succ).im + (T i.succ 0).im) / (2 * pivot T)

def schur (T : Period (d+1)) : Period d := fun i j =>
  T i.succ j.succ - ↑(pivot T * coeff T i * coeff T j) * Complex.I

theorem pivot_split (T : Period (d+1)) (hp : 0 < pivot T) (x : Vec (d+1)) :
    sqdist T x = pivot T * (x 0 + dot (coeff T) (rest x))^2 +
      sqdist (schur T) (rest x) := by
  have hs : sqdist (schur T) (rest x) =
      (∑ i : Fin d, ∑ j : Fin d, (T i.succ j.succ).im * x i.succ * x j.succ) -
        pivot T * dot (coeff T) (rest x)^2 := by
    simp only [sqdist,schur,Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re,
      dot,pow_two,rest,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [hs,sqdist,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (n := d),sum_add_distrib]
  have h : (∑ j : Fin d, (T 0 j.succ).im * x 0 * x j.succ) +
      (∑ i : Fin d, (T i.succ 0).im * x i.succ * x 0) =
      2 * pivot T * x 0 * dot (coeff T) (rest x) := by
    rw [← sum_add_distrib,dot,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold coeff rest
    field_simp
  unfold pivot at *
  linarith

theorem nonzero_rest {x : Vec (d+1)} (hx : x ≠ 0) (h : x 0 = 0) : rest x ≠ 0 := by
  intro he
  apply hx
  funext i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact congrFun he i

theorem pivot_pos {T : Period (d+1)} (ht : PositiveImag T) : 0 < pivot T := by
  have h := ht (Fin.cons 1 0) (by intro he; simpa using congrFun he 0)
  simpa [sqdist,Fin.sum_univ_succ,pivot] using h

theorem schur_pos {T : Period (d+1)} (ht : PositiveImag T) : PositiveImag (schur T) := by
  intro x hx
  let y : Vec (d+1) := Fin.cons (-dot (coeff T) x) x
  have he : rest y = x := by funext i; simp [y,rest]
  have hy : y ≠ 0 := by intro h; apply hx; rw [← he,h]; rfl
  have hh := ht y hy
  rw [pivot_split T (pivot_pos ht),he] at hh
  simpa [y] using hh

def dualBlock (p : ℝ) (l : Vec d) (U : Period d) : Period (d+1) :=
  Fin.cons (Fin.cons (↑(1/p + sqdist U l) * Complex.I)
      (fun j => ↑(-∑ i, (U i j).im * l i) * Complex.I))
    (fun i => Fin.cons (↑(-∑ j, (U i j).im * l j) * Complex.I) (U i))

theorem dual_split (p : ℝ) (l : Vec d) (U : Period d) (x : Vec (d+1)) :
    sqdist (dualBlock p l U) x =
      (x 0)^2/p + sqdist U (shift (rest x) l (-x 0)) := by
  simp only [sqdist,dualBlock,Fin.sum_univ_succ (n := d),Fin.cons_zero,Fin.cons_succ,
    Complex.mul_I_im,Complex.ofReal_re,shift,rest,neg_mul,← sum_neg_distrib,
    add_mul,sum_add_distrib,div_eq_mul_inv]
  rw [add_assoc]
  simp only [sum_mul]
  rw [sum_comm (f := fun j i => -((U i j).im * l i) * x 0 * x j.succ),add_assoc]
  refine congrArg₂ (· + ·) (by ring) ?_
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem dual_pos {p : ℝ} (hp : 0 < p) (l : Vec d) {U : Period d}
    (hu : PositiveImag U) : PositiveImag (dualBlock p l U) := by
  intro x hx
  rw [dual_split]
  by_cases h : x 0 = 0
  · have he : shift (rest x) l (-x 0) = rest x := by funext i; simp [shift,h]
    rw [he]
    exact add_pos_of_nonneg_of_pos (by positivity) (hu _ (nonzero_rest hx h))
  · exact add_pos_of_pos_of_nonneg (by positivity) (hu.nonneg _)

def inversePeriod : {d : ℕ} → Period d → Period d
  | 0, T => T
  | _+1, T => dualBlock (pivot T) (coeff T) (inversePeriod (schur T))

def amplitude : {d : ℕ} → Period d → ℂ
  | 0, _ => 1
  | _+1, T => 1 / (Real.sqrt (pivot T):ℂ) * amplitude (schur T)

theorem poisson {T : Period d} (ht : PositiveImag T) :
    PositiveImag (inversePeriod T) ∧ Transform T (inversePeriod T) (amplitude T) := by
  induction d with
  | zero => exact ⟨ht,zero_transform T T⟩
  | succ d ih =>
    obtain ⟨hu,hf⟩ := ih (schur_pos ht)
    have hp := pivot_pos ht
    have hs := dual_pos hp (coeff T) hu
    exact ⟨hs,transform_step hp ht hs (schur_pos ht) (coeff T)
      (pivot_split _ hp) (dual_split _ _ _) hf⟩

theorem gram_poisson {τ : Period d} (ht : PositiveImag τ)
    {C : Fin d → Vec d} (h : ∀ i j, C i j = C j i)
    (a a' b b' : Vec d) (c c' : ℝ) :
    series (scale 4 τ) a (quadratic C b c) *
      star (series (scale 4 τ) a' (quadratic C b' c')) =
      (∑ ρ : Bits d, amplitude (scale 2 τ) *
        ∑' u, ∑' k, transformed (scale 2 τ) (inversePeriod (scale 2 τ)) a a' C
          (half (b-b'+bits ρ)) (half (b+b'-bits ρ)) (c-c') u k) / 2^d := by
  have h2 : PositiveImag (scale 2 τ) := by simpa using ht.scaled (by norm_num : (0:ℝ) < 2)
  exact (gram ht h a a' b b' c c').trans (by simp_rw [kernel_poisson ht (poisson h2).2])

end ECSolve.Gaussian.Gram
