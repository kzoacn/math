import ECSolve.PaperGramLinear
import ECSolve.PaperGaussianEval

/-! A rational linear query for each Walsh frequency. The final multiplier
includes the phase, normalization and scaled Poisson amplitude, so that
the evaluator's restoration theorem applies with norm at most one. -/
namespace ECSolve.Gaussian.Gram
open BinaryEC.Duplication
variable {d r : ℕ}

structure Query (r : ℕ) where
  n : ℕ
  input : Eval.Input r n
  J : ℕ
  row : Fin n
  u : ℕ
  factor : ℚ × ℚ

def Query.prec (z : Query r) (t : ℕ) := t + (z.J+5) * loss r z.u

def Query.answer (z : Query r) (t V : ℕ) : ℚ × ℚ :=
  let e := Eval.entry z.input (z.prec (t+V)) z.J z.row
  (2^V * (z.factor.1 * e.re - z.factor.2 * e.im),
    2^V * (z.factor.1 * e.im + z.factor.2 * e.re))

def toC (z : ℚ × ℚ) : ℂ := ⟨z.1,z.2⟩

theorem Query.answer_eq (z : Query r) (t V : ℕ) :
    toC (z.answer t V) = 2^V * (toC z.factor *
      (Eval.view (Eval.entry z.input (z.prec (t+V)) z.J z.row)).phase) := by
  apply Complex.ext <;> simp [answer,toC,Eval.view,Complex.mul_re,Complex.mul_im]
    <;> norm_cast <;> simp

noncomputable def multiplier (T : Period r) (a : Vec r)
    (p : BinaryEC.Duplication.Lattice r) (A : ℂ) (V : ℕ) :=
  A / 2^V * weight (-radius T a p)

def Query.Certified (z : Query r) (T : Period r) (a w : Vec r) (A : ℂ) (t V : ℕ) : Prop :=
  ∃ (p : BinaryEC.Duplication.Lattice r) (rows : ℕ → Fin z.n → Cell)
      (weights : ℕ → Fin z.n → Bits r → ℂ),
    (Eval.tables z.input rows weights (z.prec (t+V))).Valid z.u z.J
      (err r z.u (t+V) z.J 0) ∧
    rows z.J z.row = exactCell T a w p ∧
    ‖toC z.factor - multiplier T a p A V‖ ≤ err r z.u (t+V) z.J 0

theorem Query.accurate (z : Query r) {T : Period r} (ht : PositiveImag T)
    {a w : Vec r} {A : ℂ} {t V : ℕ} (ha : ‖A‖ ≤ 2^V)
    (h : z.Certified T a w A t V) :
    ‖toC (z.answer t V) - A * theta T a w‖ ≤ 1/(2:ℝ)^t := by
  obtain ⟨p,rows,weights,hv,he,hf⟩ := h
  have hm : ‖multiplier T a p A V‖ ≤ 1 := by
    rw [multiplier,norm_mul,norm_div,norm_pow,Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr ha)
      (norm_nonneg _)).trans (by rw [one_mul]; exact weight_norm (ht.nonneg _))
  let tab := Eval.tables z.input rows weights (z.prec (t+V))
  have hs := tab.restored hv z.row hm hf (out := toC z.factor * (tab.approx z.J z.row).phase)
    (by rw [sub_self,norm_zero]; positivity)
  change ‖_ - _ * (rows z.J z.row).phase‖ ≤ _ at hs
  rw [he] at hs
  have hh : (2:ℂ)^V * (multiplier T a p A V * (exactCell T a w p).phase) =
      A * theta T a w := by
    simp only [exactCell,multiplier,T_as_product]
    rw [mul_assoc (A / _),← mul_assoc (weight _),weight_add,neg_add_cancel]
    simp only [weight,mul_zero,Real.exp_zero,Complex.ofReal_one,one_mul]
    field_simp
  rw [answer_eq,← hh,← mul_sub,norm_mul,norm_pow,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2^V)).trans_eq ?_
  rw [pow_add]
  field_simp

def gramAnswer (z : Bits d → Query (d+d)) (t V : ℕ) : ℚ × ℚ :=
  ((∑ ρ, ((z ρ).answer t V).1) / 2^d,
    (∑ ρ, ((z ρ).answer t V).2) / 2^d)

theorem gramAnswer_eq (z : Bits d → Query (d+d)) (t V : ℕ) :
    toC (gramAnswer z t V) = (∑ ρ, toC ((z ρ).answer t V)) / 2^d := by
  rw [eq_div_iff (by positivity)]
  apply Complex.ext <;> simp [gramAnswer,toC,Complex.mul_re,Complex.mul_im,
    Complex.re_sum,Complex.im_sum] <;> norm_cast <;> simp

noncomputable def gramFactor (τ : Period d) (a a' f : Vec d) (c : ℝ) :=
  amplitude (scale 2 τ) * wave (c + dot f (a+a'))

theorem gramAnswer_error {τ : Period d} (ht : PositiveImag τ)
    {C : Fin d → Vec d} (h : ∀ i j, C i j = C j i)
    (a a' b b' : Vec d) (c c' : ℝ) (z : Bits d → Query (d+d)) (t V : ℕ)
    (ha : ‖amplitude (scale 2 τ)‖ ≤ 2^V)
    (hz : ∀ ρ : Bits d, (z ρ).Certified (gramPeriod τ C)
      (center C a a' (half (b+b'-bits ρ))) (linear C a a' (half (b-b'+bits ρ)))
      (gramFactor τ a a' (half (b-b'+bits ρ)) (c-c')) t V) :
    ‖toC (gramAnswer z t V) - series (scale 4 τ) a (quadratic C b c) *
      star (series (scale 4 τ) a' (quadratic C b' c'))‖ ≤ 1/(2:ℝ)^t := by
  rw [gramAnswer_eq,gram_linear ht h,← sub_div,norm_div,norm_pow,Complex.norm_ofNat,
    div_le_iff₀ (by positivity),← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ : Bits d, 1/(2:ℝ)^t)
    (Finset.sum_le_sum fun ρ _ => ?_) ?_)
  · rw [← mul_assoc]
    exact (z ρ).accurate (gramPeriod_positive ht C)
      (by simp only [norm_mul,wave_norm,mul_one]; exact ha) (hz ρ)
  · simp [Bits,mul_comm]

/-- The reciprocal lower bound on the starting form survives elimination.
This controls the multiplier without determinant or inverse estimates. -/
theorem amplitude_le {T : Period d} (ht : PositiveImag T) (h : ℕ)
    (hl : ∀ x, euclidean x ≤ 2^h * sqdist T x) :
    ‖amplitude T‖ ≤ 2^(h*d) := by
  induction d with
  | zero => simp [amplitude]
  | succ d ih =>
    have hs (x : Vec d) : euclidean x ≤ 2^h * sqdist (schur T) x := by
      let y : Vec (d+1) := Fin.cons (-dot (coeff T) x) x
      have he : rest y = x := by funext i; simp [rest,y]
      have h1 := hl y
      rw [pivot_split T (pivot_pos ht),he] at h1
      have h2 : euclidean x ≤ euclidean y := by
        simp only [euclidean,Fin.sum_univ_succ (n := d),y,Fin.cons_succ]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact h2.trans (by simpa [y] using h1)
    have hp : 1 ≤ 2^h * pivot T := by
      simpa [euclidean,sqdist,Fin.sum_univ_succ,pivot] using hl (Fin.cons 1 0)
    have hr : 1 / Real.sqrt (pivot T) ≤ 2^h := by
      have ht' := pivot_pos ht
      rw [div_le_iff₀ (Real.sqrt_pos.mpr ht')]
      have hh : (1:ℝ) ≤ (2^h * Real.sqrt (pivot T))^2 := by
        rw [mul_pow,Real.sq_sqrt ht'.le]
        refine hp.trans (mul_le_mul_of_nonneg_right ?_ ht'.le)
        exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)
      nlinarith [show (0:ℝ) ≤ 2^h * Real.sqrt (pivot T) by positivity]
    rw [amplitude,norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Nat.mul_succ,pow_add,mul_comm (2^(h*d):ℝ)]
    exact mul_le_mul hr (ih (schur_pos ht) hs) (norm_nonneg _) (by positivity)

end ECSolve.Gaussian.Gram
