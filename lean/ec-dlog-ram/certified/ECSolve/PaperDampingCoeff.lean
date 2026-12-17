import ECSolve.PaperDampingAtom

namespace ECSolve.Damping
open Gaussian.Gram BinaryEC.Duplication Finset
open scoped Real

def twist {N : ℕ} (s k r w : ℕ) (a : ℕ → ℚ) (b j : ZMod N) : ℚ × ℚ :=
  if j.val < w then
    let z := amplified (k+r) s ((s:ℚ)*j.val/w) ((-(j*b)).val/(N:ℚ))
    (a j.val*z.1,a j.val*z.2)
  else (0,0)

def coefficient {N : ℕ} [NeZero N] (s k r w : ℕ) (a : ℕ → ℚ) (b : ZMod N) : ℚ × ℚ :=
  let v := ∑ j, twist s k r w a b j
  (v.1/N,v.2/N)

theorem wave_eq {N : ℕ} [NeZero N] (j : ZMod N) :
    wave (((j.val:ℚ)/N:ℚ):ℝ) = ZMod.stdAddChar j := by
  have he := ZMod.stdAddChar_coe (N := N) (j.val:ℤ)
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at he
  rw [he,wave]
  push_cast
  congr 1
  ring

variable (v : Axis) (a : ℕ → ℚ) {r : ℕ}
  (ha : ∀ j < v.width, (a j:ℂ) = v.weight j)
  (hr : ∀ j < v.width, ‖v.weight j‖ ≤ (2:ℝ)^r)

include ha hr in
theorem twist_error (h s k : ℕ) (b j : ZMod (v.period h)) :
    ‖toC (twist s k r v.width a b j) -
      ZMod.stdAddChar (-(j*b)) * v.table h (π*s) j‖ ≤ 1/(2:ℝ)^k := by
  by_cases hj : j.val < v.width
  · let x := (s:ℚ)*j.val/v.width
    let y := ((-(j*b)).val:ℚ)/(v.period h:ℚ)
    have hs : x ≤ s := by
      have hw : (0:ℚ) < v.width := by exact_mod_cast v.positive
      exact (div_le_iff₀ hw).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) (by positivity))
    have hx : (π*s) * v.ratio j.val = π*(x:ℝ) := by unfold x Axis.ratio; push_cast; ring
    have he := amplified_error (k+r) s x y (by unfold x; positivity) hs
    have ht : toC (twist s k r v.width a b j) = (a j.val:ℂ)*toC (amplified (k+r) s x y) := by
      rw [twist,ite_eq_left hj]
      apply Complex.ext <;> simp [toC,x,y]
    rw [ht,ha _ hj,Axis.table,Axis.target,ite_eq_left hj,hx,← wave_eq,mul_left_comm,
      ← mul_sub,norm_mul]
    apply (mul_le_mul (hr _ hj) he (norm_nonneg _) (by positivity)).trans
    rw [pow_add]
    exact le_of_eq (by field_simp)
  · simp [twist,hj,toC,Axis.table,Axis.target]
    change ‖(0:ℂ)‖ ≤ _; rw [norm_zero]; positivity

theorem toC_sum {I : Type*} (S : Finset I) (f : I → ℚ × ℚ) :
    toC (∑ i ∈ S, f i) = ∑ i ∈ S, toC (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [toC]; rfl
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    apply Complex.ext <;> simp [toC]

include ha hr in
theorem coefficient_error (h s k : ℕ) (b : ZMod (v.period h)) :
    ‖toC (coefficient s k r v.width a b) - v.coeff h (π*s) b‖ ≤ 1/(2:ℝ)^k := by
  let N := v.period h
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have ht : toC (coefficient s k r v.width a b) =
      (toC (∑ j, twist s k r v.width a b j))/(N:ℂ) := by
    rw [← Complex.ofReal_natCast]
    apply Complex.ext <;> simp [toC,coefficient,N]
  rw [ht,toC_sum,Axis.coeff,ZMod.dft_apply,← div_eq_inv_mul,← sub_div,← sum_sub_distrib,
    norm_div,Complex.norm_natCast,div_le_iff₀ hn]
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ (1/(2:ℝ)^k) (fun j _ => ?_)).trans_eq ?_
  · exact twist_error v a ha hr h s k b j
  · rw [card_univ,ZMod.card,nsmul_eq_mul,mul_comm]
end ECSolve.Damping
