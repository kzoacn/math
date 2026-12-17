import ECSolve.TunedPolicy

/-!
# Concrete time bounds for a common main program

The leading polynomial exponent k comes only from the computation on
Job.word. The polynomial exponent a of the preprocessor disappears from
the leading term after taking logarithms.
-/

namespace ECSolve.Tuned
open Primary TraceCRT.BinaryPT ECIdentity.Rate

namespace Job

variable (i : Job)

theorem budget_pos : 0 < i.budget :=
  Nat.add_pos_right _ (Nat.pow_pos (Nat.succ_pos _))

theorem span_le : i.span ≤ 2*i.budget := by
  have h := Nat.size_pos.mpr i.budget_pos
  cases he : i.budget.size with
  | zero => omega
  | succ k =>
    have hk : k < i.budget.size := by omega
    unfold span
    rw [he,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_size.mp hk)

theorem code_le : i.code.width ≤ i.D.word.width + i.budget + 4 := by
  have hb : i.B.size ≤ i.B := Nat.size_le.mpr Nat.lt_two_pow_self
  have hd : i.d.size ≤ (i.d+1)^(i.d+1) :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans
      ((Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))
  unfold code budget scale CurveInput.word
  simp only [width_encode_prod,width_encode_nat]
  omega

theorem start_le : i.D.word.width + 2 ≤ 42 * bitSpan i.D.q + 25 := by
  have := i.D.width_le
  have := size_le_bitSpan i.D.q
  omega

theorem word_le : (word i).width + 2 ≤ 42 * bitSpan i.D.q + 3 * i.budget + 32 := by
  have := i.start_le
  have := i.code_le
  have := i.span_le
  unfold word
  rw [width_padded]
  omega

end Job

def steps (d : ℕ → ℕ) (a k n : ℕ) :=
  (42*n+25)^a + 24*load d n + (42*n+3*load d n+32)^k

def multiSteps (d : ℕ → ℕ) (a k n : ℕ) := 6 * steps d a k n

def singleSteps (d : ℕ → ℕ) (a k n : ℕ) :=
  3 * steps d a k n * (84*n+46+steps d a k n+3)

section Rates
variable {d : ℕ → ℕ} {t : ℝ} {k : ℕ} (a : ℕ)

theorem steps_rate (hd : Tuning d t) (hk : 0 < k) :
    ScaleRate (steps d a k) (k * factor t) := by
  have hf := (factor_pos hd.positive).le
  have hle : factor t ≤ (k:ℝ)*factor t :=
    le_mul_of_one_le_left hf (by exact_mod_cast hk)
  have hw := (ScaleRate.const 42 (by decide)).mul ScaleRate.linear
  have hs := load_rate hd
  have ha := (hw.add (ScaleRate.const 25 (by decide))).pow a
  have hb := (ScaleRate.const 24 (by decide)).mul hs
  have hc := ((hw.add ((ScaleRate.const 3 (by decide)).mul hs)).add
    (ScaleRate.const 32 (by decide))).pow k
  simpa only [steps,zero_add,max_self,mul_zero,max_eq_right hf,max_eq_left hf,
    max_eq_right hle] using! (ha.add hb).add hc

theorem multi_rate (hd : Tuning d t) (hk : 0 < k) :
    ScaleRate (multiSteps d a k) (k * factor t) := by
  simpa only [multiSteps,zero_add] using!
    (ScaleRate.const 6 (by decide)).mul (steps_rate a hd hk)

theorem single_rate (hd : Tuning d t) (hk : 0 < k) :
    ScaleRate (singleSteps d a k) (2 * (k * factor t)) := by
  have hs := steps_rate a hd hk
  have hw := ((ScaleRate.const 84 (by decide)).mul ScaleRate.linear).add
    (ScaleRate.const 46 (by decide))
  have hp := mul_nonneg (Nat.cast_nonneg k) (factor_pos hd.positive).le
  have h := ((ScaleRate.const 3 (by decide)).mul hs).mul
    ((hw.add hs).add (ScaleRate.const 3 (by decide)))
  rw [two_mul]
  simpa only [singleSteps,zero_add,max_self,max_eq_right hp,max_eq_left hp] using! h

end Rates

end ECSolve.Tuned
