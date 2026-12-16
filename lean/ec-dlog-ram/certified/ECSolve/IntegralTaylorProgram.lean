import ECSolve.IntegralWeightProgram
import ECSolve.IntegralBits

/-!
# Binary programs for rational complex powers and Taylor evaluation

The height argument uses the product of the two input denominators. In
particular the power loop has polynomial-width state for any pair of
rationals supplied to it by a binary program.
-/

namespace ECSolve.Integral.Program

open Finset BinaryEC BinaryEC.Moment BinaryEC.ThetaBox ECSolve.TraceCRT.BinaryPT

def pairDen (x : Pair) := x.1.den * x.2.den

theorem pair_denom (x : Pair) : Denom (pairDen x) (encode x).width := by
  have h (q : ℚ) : Denom q.den (encode q).width :=
    ⟨q.den_pos, (RatBound.of_width q).den⟩
  exact ((h x.1).mul (h x.2)).mono (Nat.le_succ _)

theorem rational_size (q : ℚ) : ‖(q : ℂ)‖ ≤ (2 : ℝ)^(encode q).width := by
  have he : (q : ℂ) = (q.num : ℂ) / (q.den : ℂ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  rw [he, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  apply (div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos)).trans
  rw [← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast (RatBound.of_width q).num

theorem pair_height (x : Pair) :
    Height (pairDen x) (encode x).width (embed (embedPair x)) := by
  rw [pair_formula]
  constructor
  · apply ComplexGrid.integral
    rw [ComplexGrid, Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
      Complex.ratCast_re, Complex.ratCast_re, Complex.ratCast_im, Complex.ratCast_im,
      neg_zero, add_zero, zero_add]
    exact ⟨(rational_grid x.1).enlarge (dvd_mul_right _ _),
      (rational_grid x.2).enlarge (dvd_mul_left _ _)⟩
  · apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_I, mul_one, width_encode_prod, pow_succ, mul_two]
    exact add_le_add ((rational_size x.1).trans (pow_le_pow_right₀ (by norm_num)
      (Nat.le_add_right _ _))) ((rational_size x.2).trans (pow_le_pow_right₀ (by norm_num)
      (Nat.le_add_left _ _)))

def ratWidth (k : ℕ) := (k+5)+(k+2)+1

def pairWidth (k : ℕ) := ratWidth k + ratWidth k + 1

theorem pair_width {x : Pair} {k : ℕ} (h : PairBits x k) :
    (encode x).width ≤ pairWidth k :=
  Nat.succ_le_succ (Nat.add_le_add (width_rat_of_bound h.1.1 h.1.2)
    (width_rat_of_bound h.2.1 h.2.2))

variable {I : Type} {X : I → Tree} {x y : I → Pair} {q : I → ℚ} {n : I → ℕ}

theorem width_small (hs : Small X n) : Small X (fun i => pairWidth (n i)) := by
  have ht := ((hs.add (Small.const X 5)).add (hs.add (Small.const X 2))).succ
  exact (ht.add ht).succ

theorem scale_program (hq : P X q) (hx : P X x) : P X (fun i => scale (q i) (x i)) :=
  (hq.qmul hx.fst).pair (hq.qmul hx.snd)

theorem times_program (hx : P X x) (hy : P X y) : P X (fun i => times (x i) (y i)) :=
  ((hx.fst.qmul hy.fst).qsub (hx.snd.qmul hy.snd)).pair
    ((hx.fst.qmul hy.snd).qadd (hx.snd.qmul hy.fst))

theorem power_program (hx : P X x) (hn : P X n) (hs : Small X n) :
    P X (fun i => power (x i) (n i)) := by
  refine hn.loop hs (fun i j => power (x i) j) ?_ (P.const X ((1,0) : Pair)) ?_
  · have hv := hx.width.mul hs
    obtain ⟨k,hk⟩ := width_small (hv.add hv)
    exact ⟨k, fun i _ hj =>
      (pair_width (power_size (pair_height (x i)) (pair_denom (x i)) hj)).trans (hk i)⟩
  · intro J Y σ he j _ _ hstate
    exact times_program hstate (hx.pull he)

theorem taylorTerm_program (hx : P X x) (hn : P X n) (hs : Small X n) :
    P X (fun i => taylorTerm (x i) (n i)) :=
  scale_program ((P.const X (1 : ℚ)).qdiv (factorial hn hs).qnat) (power_program hx hn hs)

theorem taylor_program (hx : P X x) (hn : P X n) (hs : Small X n) :
    P X (fun i => taylor (x i) (n i)) := by
  unfold taylor
  refine hn.succ.qpairSumRange hs.succ ?_
  intro J Y σ he k hk hp
  exact taylorTerm_program (hx.pull he) hp
    ((hs.pull he).mono fun t => Nat.le_of_lt_succ (hk t))

theorem piTerm_program (b : ℕ) (hn : P X n) (hs : Small X n) :
    P X (fun i => PiSeries.term b (n i)) := by
  have ht := ((P.const X 2).nmul hn).succ
  have hu := ((Small.const X 2).mul hs).succ
  exact (((P.const X (-1 : ℚ)).qpow hn hs).qmul
    ((P.const X (1 / (b : ℚ))).qpow ht hu)).qdiv ht.qnat

theorem piPartial_program (b : ℕ) (hn : P X n) (hs : Small X n) :
    P X (fun i => PiSeries.partialSum b (n i)) := by
  unfold PiSeries.partialSum
  refine hn.qsumRange hs ?_
  intro J Y σ he k hk hp
  exact piTerm_program b hp ((hs.pull he).mono fun t => (hk t).le)

theorem pi_program (hn : P X n) (hs : Small X n) :
    P X (fun i => ThetaPoisson.piApprox (n i)) := by
  have ht := ((P.const X 25).nmul hn).nadd (P.const X 3)
  have hu := ((Small.const X 25).mul hs).add (Small.const X 3)
  exact (P.const X (4 : ℚ)).qmul ((piPartial_program 2 ht hu).qadd (piPartial_program 3 ht hu))

end ECSolve.Integral.Program
