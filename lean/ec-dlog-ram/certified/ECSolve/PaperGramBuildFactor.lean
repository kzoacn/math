import ECSolve.PaperGramBuild

/-! Approximate the scaled prefactor using one integer square root and
one rational Gaussian term. -/
namespace ECSolve.Gaussian.Gram.RatForm
open BinaryEC.Duplication
variable {r : ℕ}
local notation "Pt" => BinaryEC.Duplication.Lattice r

theorem root_all (k : ℕ) (x : ℚ) :
    |(Eval.root k x:ℝ) - Real.sqrt x| ≤ 1/(2:ℝ)^k := by
  by_cases hx : 0 ≤ x
  · let a := x * Eval.grid k ^ 2
    let N := ⌊a⌋₊
    let j := N.sqrt
    have ha : 0 ≤ a := by unfold a; positivity
    have hl : (j:ℚ)^2 ≤ a :=
      (show (j:ℚ)^2 ≤ N by exact_mod_cast (show j^2 ≤ N by rw [sq]; exact Nat.sqrt_le _)).trans
        (Nat.floor_le ha)
    have hu : a < ((j:ℚ)+1)^2 := by
      apply (Nat.lt_floor_add_one a).trans_le
      have hh : N+1 ≤ (j+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
      exact_mod_cast hh
    have hp : 0 < Eval.grid k := by unfold Eval.grid; positivity
    have hlo : (Eval.root k x)^2 ≤ x := by
      change ((j:ℚ)/Eval.grid k)^2 ≤ x
      rw [div_pow,div_le_iff₀ (by positivity)]
      exact hl
    have hhi : x ≤ (Eval.root k x+1/Eval.grid k)^2 := by
      change x ≤ ((j:ℚ)/Eval.grid k + 1/Eval.grid k)^2
      rw [← add_div,div_pow,le_div_iff₀ (by positivity)]
      exact hu.le
    have hb : (Eval.root k x:ℝ)^2 ≤ x := by exact_mod_cast hlo
    have hd : (x:ℝ) ≤ ((Eval.root k x:ℝ)+1/(2:ℝ)^k)^2 := by
      unfold Eval.grid at hhi
      simpa using (Rat.cast_le (K := ℝ)).mpr hhi
    have hn : 0 ≤ (Eval.root k x:ℝ) := by unfold Eval.root Eval.grid; positivity
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      ((Real.le_sqrt hn (by exact_mod_cast hx)).mpr hb))]
    linarith [Real.sqrt_le_iff.mpr ⟨by positivity,hd⟩]
  · have hn : x * Eval.grid k^2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) (sq_nonneg _)
    rw [Real.sqrt_eq_zero_of_nonpos (by exact_mod_cast (le_of_not_ge hx))]
    simp [Eval.root,Nat.floor_of_nonpos hn]

namespace Input
variable (Y : Input r)

def energy (p : Pt) := ∑ i, ∑ j, Y.form i j * (p i - Y.a i) * (p j - Y.a j)

theorem energy_eq (p : Pt) :
    (Y.energy p:ℝ) = radius (period Y.form) (vec Y.a) p := by
  simp [energy,period,vec,radius,sqdist,embed]

def prefactor (p : Pt) (k V : ℕ) : ℚ × ℚ :=
  let s := Eval.root (k+2) Y.amp / 2^V
  let z := evalAtom (k+2) (Y.energy p) Y.phase
  (s*z.1,s*z.2)

theorem prefactor_error (ht : PositiveImag (period Y.form)) (p : Pt) (k V : ℕ)
    (ha : ‖Y.factor‖ ≤ 2^V) :
    ‖toC (Y.prefactor p k V) - multiplier (period Y.form) (vec Y.a) p Y.factor V‖ ≤
      1/(2:ℝ)^k := by
  let a : ℂ := (Real.sqrt Y.amp:ℂ) / 2^V
  let b : ℂ := (Eval.root (k+2) Y.amp:ℂ) / 2^V
  let s := decay (Y.energy p)
  let z := evalAtom (k+2) (Y.energy p) Y.phase
  have hn : 0 ≤ Y.energy p := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    rw [energy_eq]
    exact ht.nonneg _
  have hu : ‖a‖ ≤ 1 := by
    rw [factor,norm_mul,wave_norm,mul_one] at ha
    unfold a
    rw [norm_div,norm_pow,Complex.norm_ofNat]
    exact (div_le_one (by positivity)).mpr ha
  have hb : ‖b-a‖ ≤ 1/(2:ℝ)^(k+2) := by
    unfold a b
    rw [← sub_div,norm_div,norm_pow,Complex.norm_ofNat,← Complex.ofReal_ratCast,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (root_all _ _)
  have hs : ‖s * wave Y.phase‖ ≤ 1 := by
    rw [norm_mul,wave_norm,mul_one,decay_norm,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (by exact_mod_cast hn)
  have he : toC (Y.prefactor p k V) = b * toC z := by
    apply Complex.ext <;> simp [prefactor,b,z,toC,Complex.mul_re,Complex.mul_im]
      <;> norm_cast <;> simp
  have hm : multiplier (period Y.form) (vec Y.a) p Y.factor V = a * (s * wave Y.phase) := by
    unfold multiplier factor a s decay weight
    rw [energy_eq,mul_neg,neg_mul]
    ring
  rw [he,hm]
  refine (approx_mul hu hb (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    (evalAtom_error (k+2) _ Y.phase hn)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hs (by positivity)) le_rfl).trans ?_
  rw [pow_succ _ (k+2),pow_add]
  field_simp
  norm_num
end Input
end ECSolve.Gaussian.Gram.RatForm
