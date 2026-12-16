import ECSolve.PaperGramRunTail
import UnitPhase

/-! Executable rational evaluation of the terminal term. Clip large
energies before forming the exponential series. -/
namespace ECSolve.Gaussian.Gram
open BinaryEC.Duplication BinaryEC.ThetaBox BinaryEC.ThetaPoisson BinaryEC
open scoped Real

def expPoly (x : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, x^j / j.factorial

def realDecay (P : ℕ) (x : ℚ) : ℚ :=
  if P+1 ≤ x then 0 else
    expPoly (-PiSeries.approx (P+1) * x) (16*(P+1)+(P+1))

theorem expPoly_tail (P : ℕ) (x : ℚ) (hx : |(x:ℝ)| ≤ 4*(P+1)) :
    ‖Complex.exp (x:ℂ) - (expPoly x (16*(P+1)+(P+1)):ℂ)‖ ≤ 1/(2:ℝ)^(P+1) := by
  have h : Real.exp (2 * ‖(x:ℂ)‖) ≤ (2:ℝ)^(16*(P+1)) := by
    rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ Real.exp ((8*(P+1):ℕ) * (1:ℝ)) := by
        rw [Real.exp_le_exp]
        push_cast
        linarith
      _ = _ := Real.exp_natCast_mul _ _
      _ ≤ ((2:ℝ)^2)^(8*(P+1)) :=
        pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_three]) _
      _ = _ := by rw [← pow_mul,← mul_assoc]; rfl
  unfold expPoly
  push_cast
  refine (Moment.exp_tail _ _).trans ((div_le_div_of_nonneg_right h (by positivity)).trans ?_)
  rw [pow_add]
  exact le_of_eq (by field_simp)

theorem decay_error (P : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    ‖decay (x:ℝ) - (realDecay P x:ℂ)‖ ≤ 1/(2:ℝ)^P := by
  have hx' : (0:ℝ) ≤ x := by exact_mod_cast hx
  unfold realDecay
  split
  next h =>
    rw [Rat.cast_zero,sub_zero,decay_norm,neg_mul,Real.exp_neg]
    rw [← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    refine (pow_le_pow_left₀ (by norm_num) two_le_exp P).trans ?_
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    have hh : (P:ℝ)+1 ≤ x := by exact_mod_cast h
    nlinarith [Real.pi_pos]
  next h =>
    have hh : (x:ℝ) < P+1 := by exact_mod_cast (lt_of_not_ge h)
    let r := PiSeries.approx (P+1)
    obtain ⟨hl,hu,he⟩ := PiSeries.spec (P+1)
    have hr : |((-r*x:ℚ):ℝ)| ≤ 4*(P+1) := by
      unfold r
      push_cast
      rw [neg_mul,abs_neg,abs_of_nonneg (by positivity)]
      nlinarith
    have hp : ‖decay (x:ℝ) - Complex.exp ((-r*x:ℚ):ℂ)‖ ≤ 1/(2:ℝ)^(P+1) := by
      rw [decay,Complex.ofReal_exp,← Complex.ofReal_ratCast]
      have hr' : (0:ℝ) < r := hl
      refine (exp_lipschitz (by simp; positivity) (by simp; positivity)).trans ?_
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      push_cast
      rw [← sub_mul,abs_mul,abs_of_nonneg hx',neg_sub_neg,abs_sub_comm]
      have h2 : (x:ℝ) ≤ 2^(P+1) := by
        apply hh.le.trans
        exact_mod_cast (Nat.lt_two_pow_self (n := P+1)).le
      have he' : |π - (r:ℝ)| ≤ 1/(2:ℝ)^((P+1)+(P+1)) :=
        he.le.trans (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega)))
      refine (mul_le_mul he' h2 hx' (by positivity)).trans ?_
      rw [pow_add]
      exact le_of_eq (by field_simp)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add hp (expPoly_tail P _ hr)).trans_eq (by rw [pow_succ]; field_simp; ring))

def evalAtom (m : ℕ) (s q : ℚ) : ℚ × ℚ :=
  let z := unitPhasePair (m+3) q
  let r := realDecay (m+3) s
  (r*z.1,r*z.2)

theorem evalAtom_eq (m : ℕ) (s q : ℚ) :
    toC (evalAtom m s q) =
      (realDecay (m+3) s:ℂ) * Moment.embed (unitPhase (m+3) q) := by
  rw [unitPhase,pair_formula]
  apply Complex.ext <;> simp [evalAtom,toC,Complex.mul_re,Complex.mul_im]

theorem evalAtom_error (m : ℕ) (s q : ℚ) (hs : 0 ≤ s) :
    ‖toC (evalAtom m s q) - decay (s:ℝ) * wave (q:ℝ)‖ ≤ 1/(2:ℝ)^(m+1) := by
  have hq := unitPhase_error (m+3) q
  rw [E_real,norm_sub_rev] at hq
  have hd := decay_error (m+3) s hs
  rw [norm_sub_rev] at hd
  have hn : ‖decay (s:ℝ)‖ ≤ 1 := by
    rw [decay_norm,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (by exact_mod_cast hs)
  rw [evalAtom_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (decay (s:ℝ) *
    Moment.embed (unitPhase (m+3) q)) _).trans ?_
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul hd (unitPhase_norm _ _) (norm_nonneg _) (by positivity))
    (mul_le_mul hn hq (norm_nonneg _) (by positivity))).trans ?_
  rw [pow_add,pow_add]
  field_simp
  norm_num

end ECSolve.Gaussian.Gram
