import ECSolve.PaperDampingCoeff

namespace ECSolve.Damping
open Gaussian.Gram Finset
open scoped Real

def times (x y : ℚ × ℚ) := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)

theorem times_eq (x y : ℚ × ℚ) : toC (times x y) = toC x * toC y := by
  apply Complex.ext <;> simp [times,toC]

def multiply : {h : ℕ} → (Fin h → ℚ × ℚ) → ℚ × ℚ
  | 0,_ => (1,0)
  | _+1,f => times (f 0) (multiply (fun i => f i.succ))

theorem multiply_eq {h : ℕ} (f : Fin h → ℚ × ℚ) :
    toC (multiply f) = ∏ i, toC (f i) := by
  induction h with
  | zero => apply Complex.ext <;> simp [multiply,toC]
  | succ h ih => rw [multiply,times_eq,ih,Fin.prod_univ_succ]

theorem product_error {h : ℕ} (f g : Fin h → ℂ) {R ε : ℝ} (hr : 1 ≤ R)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hf : ∀ i, ‖f i‖ ≤ R) (hg : ∀ i, ‖g i-f i‖ ≤ ε) :
    ‖(∏ i, g i) - ∏ i, f i‖ ≤ ε*(4*R)^h := by
  induction h with
  | zero => simpa
  | succ h ih =>
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    let F := ∏ i : Fin h, f i.succ
    let G := ∏ i : Fin h, g i.succ
    have hG : ‖g 0‖ ≤ 2*R := by linarith [norm_sub_norm_le (g 0) (f 0),hg 0,hf 0]
    have hF : ‖F‖ ≤ (4*R)^h := by
      rw [show F = ∏ i : Fin h, f i.succ from rfl,norm_prod]
      simpa using prod_le_prod₀ (s := (univ : Finset (Fin h)))
        (fun i _ => norm_nonneg (f i.succ)) (fun i _ => by linarith [hf i.succ] : ∀ i ∈ univ,
          ‖f (Fin.succ (i : Fin h))‖ ≤ 4*R)
    have h₁ := ih (fun i => f i.succ) (fun i => g i.succ)
      (fun i => hf i.succ) (fun i => hg i.succ)
    change ‖g 0 * G - f 0 * F‖ ≤ _
    rw [show g 0*G-f 0*F = g 0*(G-F)+(g 0-f 0)*F by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,pow_succ]
    refine (add_le_add (mul_le_mul hG h₁ (norm_nonneg _) (by linarith))
      (mul_le_mul (hg 0) hF (norm_nonneg _) he)).trans ?_
    have hp : 0 ≤ ε*(4*R)^h := mul_nonneg he (pow_nonneg (by linarith) _)
    nlinarith [mul_le_mul_of_nonneg_right hr hp]

variable {h : ℕ} (v : Fin h → Axis) (a : Fin h → ℕ → ℚ) {r : ℕ}

def guardBits (s r k : ℕ) := k + (2+weightBits v s r)*h

def rationalWeight (s r k : ℕ) (b : Frequency v) :=
  multiply (fun i => coefficient s (guardBits v s r k) r (v i).width (a i) (b i))

theorem weight_error (ha : ∀ i j, j < (v i).width → (a i j:ℂ) = (v i).weight j)
    (hr : ∀ i j, j < (v i).width → ‖(v i).weight j‖ ≤ (2:ℝ)^r)
    (s k : ℕ) (b : Frequency v) :
    ‖toC (rationalWeight v a s r k b) - weight v (π*s) b‖ ≤ 1/(2:ℝ)^k := by
  have hc (i : Fin h) : ‖(v i).coeff h (π*s) (b i)‖ ≤ (2:ℝ)^weightBits v s r := by
    have hh := ((v i).coeff_mass h (by positivity : 0 ≤ (2:ℝ)^r)
      (by positivity : 0 ≤ π*s) (hr i))
    refine ((single_le_sum (f := fun z => ‖(v i).coeff h (π*s) z‖)
      (fun _ _ => norm_nonneg _) (mem_univ (b i))).trans hh).trans ?_
    have hd : Nat.clog 2 (v i).width + (r + 5*s) ≤ weightBits v s r :=
      single_le_sum (f := fun j => Nat.clog 2 (v j).width + (r+5*s))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd)
    rw [pow_add,pow_add]
    exact mul_le_mul (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (v i).width)
      (mul_le_mul_of_nonneg_left (exp_pi s).2 (by positivity)) (by positivity) (by positivity)
  rw [rationalWeight,multiply_eq,weight]
  refine (product_error _ _ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num)) |>.trans_eq (by norm_num))
    hc (fun i => coefficient_error (v i) (a i) (ha i) (hr i) h s _ (b i))).trans ?_
  rw [guardBits,pow_add,pow_mul,pow_add,show (2:ℝ)^2 = 4 by norm_num]
  exact le_of_eq (by field_simp)
end ECSolve.Damping
