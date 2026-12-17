import ECSolve.TunedCore
import ECSolve.SizeRateTuning

/-!
# Computing arbitrary digit parameters from the original binary word

The policy may affect the preprocessing polynomial. It will not affect
the polynomial exponent charged to the main computation on the expanded
word. The change of scale, the parameter computation, and the unexpanded
input all count toward the time bound.
-/

namespace ECSolve.Tuned
open Primary TraceCRT.BinaryPT ECIdentity.Rate SizeRate

def base (n d : ℕ) := 2^ceilQuot n d + 1

theorem base_eq (n d : ℕ) : base n d = oddBase n d := by
  rw [base,ceilQuot_eq]
  rfl

theorem covers {n d : ℕ} (hd : 0 < d) : n ≤ ceilQuot n d * d := by
  rw [ceilQuot_eq]
  exact_mod_cast (div_le_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ))).mp
    (Nat.le_ceil ((n:ℝ)/d))

theorem base_odd {n d : ℕ} (hn : 0 < n) (hd : 0 < d) : Odd (base n d) := by
  have hp : 0 < ceilQuot n d := Nat.pos_of_ne_zero (by
    intro h
    have hw := covers (n := n) hd
    rw [h,zero_mul] at hw
    omega)
  exact (even_two.pow_of_ne_zero hp.ne').add_one

theorem fits {n d : ℕ} (hd : 0 < d) : 2^n < base n d ^ d := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (covers (n := n) hd)
  rw [pow_mul] at h
  exact h.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) hd.ne')

structure Policy (d : ℕ → ℕ) : Prop where
  positive : ∀ n, 1 < n → 0 < d n
  program : P CurveInput.word (fun D => d (bitSpan D.q))
  small : Small CurveInput.word (fun D => d (bitSpan D.q))

variable {d : ℕ → ℕ} {t : ℝ}

theorem schedule {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Policy (tunedDim u v) where
  positive := fun _ hn => tunedDim_pos hu hv hn
  program := tunedDim_program u v Algorithm.q_program.bitSpan
  small := tunedDim_small u v Algorithm.q_program.bitSpan_small

def load (d : ℕ → ℕ) (n : ℕ) := Job.scale (base n (d n)) (d n)

noncomputable def factor (t : ℝ) := max t⁻¹ (t/2)

theorem factor_pos (ht : 0 < t) : 0 < factor t :=
  (inv_pos.mpr ht).trans_le (le_max_left ..)

theorem load_rate (hd : Tuning d t) : ScaleRate (load d) (factor t) := by
  have hb : ScaleRate (fun n => base n (d n)) t⁻¹ := by
    refine ⟨fun _ _ => Nat.succ_pos _,?_⟩
    simp only [base_eq]
    exact hd.oddBase_ratio
  exact hb.add (dimPower_rate hd)

namespace Policy
variable (p : Policy d)

def job (D : CurveInput) : Job where
  D := D
  B := base (bitSpan D.q) (d (bitSpan D.q))
  d := d (bitSpan D.q)
  hd := p.positive _ (bitSpan_gt_one D.q)
  hb := base_odd (Nat.zero_lt_of_lt (bitSpan_gt_one _)) (p.positive _ (bitSpan_gt_one _))
  cap := (bitSpan_capacity (oddModulus_le D)).trans (fits (p.positive _ (bitSpan_gt_one _)))

theorem budget (D : CurveInput) : (p.job D).budget = load d (bitSpan D.q) := rfl

theorem radix : P CurveInput.word (fun D => (p.job D).B) :=
  ((P.const _ 2).npow (Algorithm.q_program.bitSpan.ceilQuot p.program)
    (Algorithm.q_program.bitSpan_small.ceilQuot _)).succ

theorem size : P CurveInput.word (fun D => (p.job D).budget) :=
  p.radix.nadd (p.program.succ.npow p.program.succ p.small.succ)

theorem span : P CurveInput.word (fun D => (p.job D).span) :=
  (P.const _ 2).npow p.size.size p.size.bitSize

theorem code : P CurveInput.word (fun D => (p.job D).code) :=
  InputBits.input.pair (p.radix.pair p.program)

def seed (D : CurveInput) := Tree.pair (.num (p.job D).span) (p.job D).code

theorem start : P CurveInput.word p.seed := p.span.raw.treePair p.code

end Policy
end ECSolve.Tuned
