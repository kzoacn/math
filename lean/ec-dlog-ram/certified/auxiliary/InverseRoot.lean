import EntryBounds

/-!
# Rational approximation of the inverse Poisson square root

We first square the desired answer algebraically. Its real part is
positive, so the sign of its imaginary part follows from its square.
An upper dyadic approximation to the modulus of this square feeds two
further upper square roots. This yields a uniform absolute accuracy,
including when the imaginary component vanishes. All three square roots
use natural-number square roots of rational radicands scaled by powers
of two.
-/

noncomputable section
namespace BinaryEC.ThetaBox

open Moment
namespace InverseRoot

/-- A natural number computed by integer division and integer square root. -/
def lowerNum (N : ℕ) (q : ℚ) : ℕ :=
  Nat.sqrt (q.num.natAbs * (2^N)^2 / q.den)

def upperNum (N : ℕ) (q : ℚ) : ℕ := lowerNum N q + 1

def upper (N : ℕ) (q : ℚ) : ℚ := (upperNum N q:ℚ) / 2^N

private theorem scale_iff (N y : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    ((y:ℝ)/2^N)^2 ≤ (q:ℝ) ↔ y^2*q.den ≤ q.num.natAbs * (2^N)^2 := by
  have hp : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have he : (q.num.natAbs:ℝ) = (q.num:ℝ) := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  rw [Rat.cast_def, div_pow, div_le_div_iff₀ (by positivity) hp, ← he]
  norm_cast

theorem upper_spec (N : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    Real.sqrt (q:ℝ) ≤ (upper N q:ℝ) ∧
      (upper N q:ℝ) ≤ Real.sqrt (q:ℝ) + 1/(2:ℝ)^N := by
  have h₁ : (lowerNum N q : ℝ) / 2^N ≤ Real.sqrt (q:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [scale_iff _ _ hq]
    exact (Nat.le_div_iff_mul_le q.den_pos).mp (Nat.sqrt_le' _)
  have h₂ : (q:ℝ) < ((upperNum N q:ℝ)/2^N)^2 := by
    apply lt_of_not_ge
    rw [scale_iff _ _ hq]
    exact not_le.mpr ((Nat.div_lt_iff_lt_mul q.den_pos).mp (Nat.lt_succ_sqrt' _))
  rw [upper]
  push_cast
  constructor
  · exact Real.sqrt_le_iff.mpr ⟨by positivity,h₂.le⟩
  · rw [upperNum,Nat.cast_add,Nat.cast_one,add_div]
    exact add_le_add_left h₁ _

private theorem coordinate (N : ℕ) {q : ℚ} {x : ℝ} (hx : 0 ≤ x)
    (hl : x^2 ≤ (q:ℝ)) (hu : (q:ℝ) ≤ x^2 + 1/(2:ℝ)^(2*N)) :
    |x - (upper N q:ℝ)| ≤ 2 * (1/(2:ℝ)^N) := by
  have hq : (0:ℝ) ≤ q := (sq_nonneg _).trans hl
  obtain ⟨h₁,h₂⟩ := upper_spec N (q := q) (by exact_mod_cast hq)
  have h₃ : x ≤ Real.sqrt (q:ℝ) := Real.le_sqrt_of_sq_le hl
  have h₄ : Real.sqrt (q:ℝ) ≤ x + 1/(2:ℝ)^N := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hu.trans ?_⟩
    rw [show 1/(2:ℝ)^(2*N) = (1/(2:ℝ)^N)^2 by rw [mul_comm 2 N,pow_mul,one_div_pow]]
    nlinarith [show 0 ≤ x*(1/(2:ℝ)^N) by positivity]
  rw [abs_of_nonpos (by linarith)]
  linarith

/-- Exact coordinates of the algebraic square of the desired value. -/
def u (a b : ℚ) := b/(a^2+b^2)
def v (a b : ℚ) := a/(a^2+b^2)

def input (a b : ℚ) : ℂ := (a:ℂ)+(b:ℂ)*Complex.I

theorem input_im (a b : ℚ) : (input a b).im = (b:ℝ) := by
  simp [input]

theorem root_pos (a b : ℚ) (hb : 0 < b) :
    0 < ((ThetaPoisson.root (input a b))⁻¹).re := by
  have h : 0 < (input a b).im := by rw [input_im]; exact_mod_cast hb
  rw [Complex.inv_re]
  exact div_pos (ThetaPoisson.root_positive h)
    (Complex.normSq_pos.mpr (ThetaPoisson.root_nonzero h))

theorem root_square (a b : ℚ) :
    (ThetaPoisson.root (input a b))⁻¹ ^ 2 = (u a b:ℂ) + (v a b:ℂ)*Complex.I := by
  rw [inv_pow,ThetaPoisson.root_sq]
  apply Complex.ext
  · rw [Complex.add_re, Complex.mul_I_re, Complex.ratCast_im, Complex.ratCast_re]
    simp [Complex.inv_re, Complex.normSq_apply, input, u, Complex.mul_re, Complex.mul_im]
    ring
  · rw [Complex.add_im, Complex.mul_I_im, Complex.ratCast_im, Complex.ratCast_re]
    simp [Complex.inv_im, Complex.normSq_apply, input, v, Complex.mul_re, Complex.mul_im]
    ring

private theorem pack_mem (N : ℕ) (x y : ℤ) :
    ((2^N : ℕ):ℂ) * ((((x:ℚ)/2^N:ℚ):ℂ) + (((y:ℚ)/2^N:ℚ):ℂ)*Complex.I) ∈
      GaussianInt.toComplex.range := by
  refine ⟨⟨x,y⟩,?_⟩
  rw [GaussianInt.toComplex_def]
  change (x:ℂ) + (y:ℂ) * Complex.I = _
  push_cast
  have hp : (2:ℂ)^N ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_add, mul_div_cancel₀ _ hp, ← mul_assoc, mul_div_cancel₀ _ hp]

def pack (N : ℕ) (x y : ℤ) : GaussianQ :=
  ⟨(((x:ℚ)/2^N:ℚ):ℂ) + (((y:ℚ)/2^N:ℚ):ℂ)*Complex.I,
    ⟨2^N,Nat.pow_pos (by decide),pack_mem N x y⟩⟩

theorem pack_re (N : ℕ) (x y : ℤ) :
    (embed (pack N x y)).re = (((x:ℚ)/2^N:ℚ):ℝ) := by
  change ((((x:ℚ)/2^N:ℚ):ℂ) + (((y:ℚ)/2^N:ℚ):ℂ)*Complex.I).re = _
  rw [Complex.add_re, Complex.mul_I_re, Complex.ratCast_im, Complex.ratCast_re, neg_zero, add_zero]

theorem pack_im (N : ℕ) (x y : ℤ) :
    (embed (pack N x y)).im = (((y:ℚ)/2^N:ℚ):ℝ) := by
  change ((((x:ℚ)/2^N:ℚ):ℂ) + (((y:ℚ)/2^N:ℚ):ℂ)*Complex.I).im = _
  rw [Complex.add_im, Complex.mul_I_im, Complex.ratCast_im, Complex.ratCast_re, zero_add]

def radius (N : ℕ) (u v : ℚ) : ℚ := upper (2*N) (u^2+v^2)
def realRad (N : ℕ) (u v : ℚ) : ℚ := (radius N u v + u)/2
def imagRad (N : ℕ) (u v : ℚ) : ℚ := (radius N u v - u)/2

/-- Both integer numerators, with common denominator `2^N`. -/
def numerators (N : ℕ) (u v : ℚ) : ℤ × ℤ :=
  let r := radius N u v
  let i : ℤ := upperNum N ((r-u)/2)
  (upperNum N ((r+u)/2), if v < 0 then -i else i)

def roundRoot (N : ℕ) (u v : ℚ) : GaussianQ :=
  let xy := numerators N u v
  pack N xy.1 xy.2

theorem roundRoot_re (N : ℕ) (u v : ℚ) :
    (embed (roundRoot N u v)).re = (upper N (realRad N u v):ℝ) := by
  simp only [roundRoot,numerators,pack_re,upper,realRad,Int.cast_natCast]

theorem roundRoot_im (N : ℕ) (u v : ℚ) :
    (embed (roundRoot N u v)).im = if v < 0 then -(upper N (imagRad N u v):ℝ)
      else (upper N (imagRad N u v):ℝ) := by
  simp only [roundRoot,numerators,pack_im,upper,imagRad]
  split
  · rw [Int.cast_neg,Int.cast_natCast,neg_div,Rat.cast_neg]
  · rw [Int.cast_natCast]

private theorem components {w : ℂ} {u v : ℚ}
    (hw : w^2 = (u:ℂ) + (v:ℂ)*Complex.I) :
    w.re^2 - w.im^2 = (u:ℝ) ∧ 2*w.re*w.im = (v:ℝ) ∧
      Real.sqrt ((u^2+v^2:ℚ):ℝ) = w.re^2+w.im^2 := by
  rw [sq] at hw
  have hx := congrArg Complex.re hw
  have hy := congrArg Complex.im hw
  rw [Complex.mul_re,Complex.add_re,Complex.mul_I_re,Complex.ratCast_im,Complex.ratCast_re,
    neg_zero,add_zero] at hx
  rw [Complex.mul_im,Complex.add_im,Complex.mul_I_im,Complex.ratCast_im,Complex.ratCast_re,
    zero_add] at hy
  refine ⟨by simpa [sq] using hx,by linarith,?_⟩
  calc
    _ = Real.sqrt ((w.re^2+w.im^2)^2) := by
      push_cast
      rw [← hx,← hy]
      congr 1
      ring
    _ = _ := Real.sqrt_sq (by positivity)

theorem roundRoot_error (N : ℕ) (u v : ℚ) (w : ℂ) (hp : 0 < w.re)
    (hw : w^2 = (u:ℂ)+(v:ℂ)*Complex.I) :
    ‖w - embed (roundRoot N u v)‖ ≤ 4 * (1/(2:ℝ)^N) := by
  obtain ⟨hx,hy,hr⟩ := components hw
  have ht := upper_spec (2*N) (q := u^2+v^2) (by positivity)
  rw [hr] at ht
  change w.re^2+w.im^2 ≤ (radius N u v:ℝ) ∧
    (radius N u v:ℝ) ≤ w.re^2+w.im^2+1/(2:ℝ)^(2*N) at ht
  have hl : 0 ≤ 1/(2:ℝ)^(2*N) := by positivity
  have h₁ := coordinate N (q := realRad N u v) hp.le
    (by unfold realRad; push_cast; linarith)
    (by unfold realRad; push_cast; linarith)
  have h₂ := coordinate N (q := imagRad N u v) (abs_nonneg w.im)
    (by unfold imagRad; push_cast; rw [sq_abs]; linarith)
    (by unfold imagRad; push_cast; rw [sq_abs]; linarith)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im, roundRoot_re, roundRoot_im]
  have hsign : (v:ℝ) < 0 ↔ w.im < 0 := by
    rw [← hy]
    constructor
    · intro h
      by_contra! hi
      exact h.not_ge (mul_nonneg (by positivity) hi)
    · intro hi
      exact mul_neg_of_pos_of_neg (by positivity) hi
  split
  · rename_i hv
    have hi := hsign.mp (by exact_mod_cast hv)
    rw [abs_of_neg hi, ← abs_neg (-w.im - _),neg_sub,sub_neg_eq_add] at h₂
    rw [sub_neg_eq_add, add_comm w.im]
    linarith
  · rename_i hv
    have hi : 0 ≤ w.im := le_of_not_gt fun h => hv (by exact_mod_cast hsign.mpr h)
    rw [abs_of_nonneg hi] at h₂
    linarith

end InverseRoot

open InverseRoot

/-- The rounded inverse square root uses only arithmetic on integers and
rationals, a sign comparison and three integer square roots. -/
def inverseRoot (P : ℕ) (a b : ℚ) : GaussianQ :=
  roundRoot (P+2) (u a b) (v a b)

def inverseRootBits (P H : ℕ) : ℕ := P+H+3

/-- The integer computation determining the two output coordinates. -/
def inverseRootNumerators (P : ℕ) (a b : ℚ) : ℤ × ℤ :=
  numerators (P+2) (u a b) (v a b)

theorem inverseRoot_repr (P : ℕ) (a b : ℚ) :
    inverseRoot P a b =
      pack (P+2) (inverseRootNumerators P a b).1 (inverseRootNumerators P a b).2 := rfl

theorem inverseRoot_error (P : ℕ) (a b : ℚ) (hb : 0 < b) :
    ‖(ThetaPoisson.root ((a:ℂ)+(b:ℂ)*Complex.I))⁻¹ - embed (inverseRoot P a b)‖ ≤
      1/(2:ℝ)^P := by
  refine (roundRoot_error (P+2) (u a b) (v a b) _ (root_pos a b hb) (root_square a b)).trans ?_
  rw [pow_add]
  exact le_of_eq (by ring)

/-- Positive imaginary part gives a lower bound on the input norm
using only the denominator of that component. -/
theorem inverseRoot_norm (a b : ℚ) {H : ℕ} (hden : b.den ≤ 2^H) (hb : 0 < b) :
    ‖(ThetaPoisson.root ((a:ℂ)+(b:ℂ)*Complex.I))⁻¹‖ ≤ (2:ℝ)^H := by
  have hp : 0 < (input a b).im := by rw [input_im]; exact_mod_cast hb
  have hi : (b:ℝ) ≤ ‖input a b‖ := by
    have h := Complex.abs_im_le_norm (input a b)
    rwa [abs_of_pos hp,input_im] at h
  have h₀ : 0 < ‖input a b‖ := lt_of_lt_of_le (by exact_mod_cast hb) hi
  have h₁ : 1 ≤ (2:ℝ)^H * (b:ℝ) := by
    have hn : (1:ℝ) ≤ b.num := by
      exact_mod_cast (show (1:ℤ) ≤ b.num by have := Rat.num_pos.mpr hb; omega)
    have hd : (b.den:ℝ) ≤ (2:ℝ)^H := by exact_mod_cast hden
    have hdp : 0 < (b.den:ℝ) := by exact_mod_cast b.den_pos
    rw [Rat.cast_def,← mul_div_assoc,le_div_iff₀ hdp,one_mul]
    exact hd.trans (le_mul_of_one_le_right (by positivity) hn)
  have h₂ : ‖input a b‖⁻¹ ≤ (2:ℝ)^H :=
    (inv_le_iff_one_le_mul₀ h₀).mpr (h₁.trans (mul_le_mul_of_nonneg_left hi (by positivity)))
  have hsq : ‖(ThetaPoisson.root (input a b))⁻¹‖^2 ≤ (2:ℝ)^H := by
    rw [← norm_pow, inv_pow,ThetaPoisson.root_sq,norm_inv,norm_mul,norm_neg,
      Complex.norm_I,one_mul]
    exact h₂
  have ht : (1:ℝ) ≤ 2^H := one_le_pow₀ (by norm_num)
  change ‖(ThetaPoisson.root (input a b))⁻¹‖ ≤ (2:ℝ)^H
  nlinarith

theorem inverseRoot_integral (P : ℕ) (a b : ℚ) :
    ((2^(P+2):ℕ):ℂ)*embed (inverseRoot P a b) ∈ GaussianInt.toComplex.range := by
  unfold inverseRoot roundRoot
  exact InverseRoot.pack_mem _ _ _

theorem inverseRoot_bits_of_den (P : ℕ) {a b : ℚ} {H : ℕ}
    (hden : b.den ≤ 2^H) (hpos : 0 < b) :
    EntryBits (inverseRootBits P H) (inverseRoot P a b) := by
  have ht : (1:ℝ) ≤ 2^H := one_le_pow₀ (by norm_num)
  have he : 1/(2:ℝ)^P ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hn : ‖embed (inverseRoot P a b)‖ ≤ (2:ℝ)^(H+1) := by
    refine (norm_le_norm_add_norm_sub ((ThetaPoisson.root ((a:ℂ)+(b:ℂ)*Complex.I))⁻¹) _).trans ?_
    refine (add_le_add (inverseRoot_norm _ _ hden hpos) (inverseRoot_error P a b hpos)).trans ?_
    rw [pow_succ]
    linarith
  refine ⟨2^(P+2),Nat.pow_pos (by decide),Nat.pow_le_pow_right (by decide)
    (by unfold inverseRootBits; omega),inverseRoot_integral P a b,?_⟩
  rw [norm_mul, Complex.norm_natCast, Nat.cast_pow, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
  rw [← pow_add,show P+2+(H+1) = inverseRootBits P H by unfold inverseRootBits; omega]

theorem inverseRoot_bits (P : ℕ) {a b : ℚ} {H : ℕ}
    (_ha : FractionBits a H) (hb : FractionBits b H) (hpos : 0 < b) :
    EntryBits (inverseRootBits P H) (inverseRoot P a b) :=
  inverseRoot_bits_of_den P hb.2 hpos

/-! ## Sizes of the integers supplied to the three square roots -/

namespace InverseRoot

variable {x y : ℚ} {H J : ℕ}

private theorem by_num {d : ℕ} {z : ℤ} (hd : 0 < d) (hD : d ≤ 2^H)
    (he : (d:ℚ)*x = z) (hz : |z| ≤ (2:ℤ)^H) : FractionBits x H :=
  fraction_bits (z := z) hd hD (by exact_mod_cast he) (by exact_mod_cast hz)

private theorem fb_mul (hx : FractionBits x H) (hy : FractionBits y J) :
    FractionBits (x*y) (H+J) := by
  apply by_num (z := x.num*y.num) (Nat.mul_pos x.den_pos y.den_pos)
  · rw [pow_add]; exact Nat.mul_le_mul hx.2 hy.2
  · rw [Nat.cast_mul, mul_mul_mul_comm, Rat.den_mul_eq_num, Rat.den_mul_eq_num,Int.cast_mul]
  · rw [pow_add,abs_mul]
    exact mul_le_mul hx.1 hy.1 (abs_nonneg _) (by positivity)

private theorem fb_add (hx : FractionBits x H) (hy : FractionBits y J) :
    FractionBits (x+y) (H+J+1) := by
  apply by_num (z := x.num*y.den+y.num*x.den) (Nat.mul_pos x.den_pos y.den_pos)
  · apply (Nat.mul_le_mul hx.2 hy.2).trans
    rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Nat.cast_mul,mul_add,mul_right_comm (x.den:ℚ) _ x,mul_assoc (x.den:ℚ) _ y,
      Rat.den_mul_eq_num,Rat.den_mul_eq_num,mul_comm (x.den:ℚ) (y.num:ℚ)]
    push_cast
    rfl
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℤ) ≤ y.den by positivity),
      abs_of_nonneg (show (0:ℤ) ≤ x.den by positivity),pow_succ,mul_two,pow_add]
    apply add_le_add
    · exact mul_le_mul hx.1 (by exact_mod_cast hy.2) (by positivity) (by positivity)
    · rw [mul_comm ((2:ℤ)^H)]
      exact mul_le_mul hy.1 (by exact_mod_cast hx.2) (by positivity) (by positivity)

private theorem fb_neg (hx : FractionBits x H) : FractionBits (-x) H := by
  simpa [FractionBits] using hx

private theorem fb_num (hx : FractionBits x H) : x.num.natAbs ≤ 2^H := by
  have h := hx.1
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

private theorem fb_inv (hx : FractionBits x H) : FractionBits x⁻¹ H := by
  constructor
  · rw [Rat.num_inv, abs_mul, abs_of_nonneg (show (0:ℤ) ≤ x.den by positivity)]
    have hs : |x.num.sign| ≤ (1:ℤ) := by
      rcases Int.sign_trichotomy x.num with h | h | h <;> simp [h]
    exact (mul_le_of_le_one_left (by positivity) hs).trans (by exact_mod_cast hx.2)
  · rw [Rat.den_inv]
    split
    · exact Nat.pow_pos (by decide)
    · exact fb_num hx

private theorem fb_div (hx : FractionBits x H) (hy : FractionBits y J) :
    FractionBits (x/y) (H+J) := by
  rw [div_eq_mul_inv]
  exact fb_mul hx (fb_inv hy)

private theorem fb_sqadd (hx : FractionBits x H) (hy : FractionBits y H) :
    FractionBits (x^2+y^2) (4*H+1) := by
  rw [sq,sq,show 4*H+1 = H+H+(H+H)+1 by omega]
  exact fb_add (fb_mul hx hx) (fb_mul hy hy)

/-- This accounts for both rational inputs and outputs and for the
numerator before division, the quotient passed to `Nat.sqrt` and
the rounded numerator produced after the square root. -/
structure OperandBits (N : ℕ) (q : ℚ) (K : ℕ) : Prop where
  argument : FractionBits q K
  scaled : q.num.natAbs * (2^N)^2 ≤ 2^K
  radicand : q.num.natAbs * (2^N)^2 / q.den ≤ 2^K
  numerator : upperNum N q ≤ 2^K
  rounded : FractionBits (upper N q) K

theorem operand_bits (N : ℕ) (hx : FractionBits x H) (h : H+N*2+1 ≤ J) :
    OperandBits N x J := by
  have hs : x.num.natAbs * (2^N)^2 ≤ 2^(H+N*2) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (fb_num hx)
  have hh : x.num.natAbs * (2^N)^2 ≤ 2^J :=
    hs.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hu : upperNum N x ≤ 2^J := by
    have ht : 2^(H+N*2) < (2:ℕ)^J := Nat.pow_lt_pow_right (by decide) h
    unfold upperNum lowerNum
    exact Nat.succ_le_of_lt (((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)).trans_lt
      (hs.trans_lt ht))
  refine ⟨hx.mono (by omega),hh,(Nat.div_le_self _ _).trans hh,hu,?_⟩
  apply by_num (d := 2^N) (z := (upperNum N x:ℤ)) (Nat.pow_pos (by decide))
    (Nat.pow_le_pow_right (by decide) (by omega))
  · unfold upper
    push_cast
    exact mul_div_cancel₀ _ (pow_ne_zero N (by norm_num))
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hu

end InverseRoot

/-- A common linear exponent for intermediate integer magnitudes. -/
def inverseRootWorkBits (P H : ℕ) : ℕ := 25*H+6*P+22

theorem inverseRoot_work_bits (P : ℕ) {a b : ℚ} {H : ℕ}
    (ha : FractionBits a H) (hb : FractionBits b H) :
    let N := P+2
    let U := u a b
    let V := v a b
    let K := inverseRootWorkBits P H
    FractionBits (a^2+b^2) K ∧ FractionBits U K ∧ FractionBits V K ∧
    OperandBits (2*N) (U^2+V^2) K ∧ OperandBits N (realRad N U V) K ∧
    OperandBits N (imagRad N U V) K := by
  intro N U V K
  have hd := fb_sqadd ha hb
  have hu : FractionBits U (5*H+1) := (fb_div hb hd).mono (by omega)
  have hv : FractionBits V (5*H+1) := (fb_div ha hd).mono (by omega)
  have hsum := fb_sqadd hu hv
  have hr : FractionBits (radius N U V) (20*H+4*N+6) :=
    (operand_bits (2*N) hsum (J := 20*H+4*N+6) (by omega)).rounded
  have ht : FractionBits 2 1 := by unfold FractionBits; decide
  have hx := fb_div (fb_add hr hu) ht
  have hy := fb_div (fb_add hr (fb_neg hu)) ht
  rw [← sub_eq_add_neg] at hy
  have hK : K = 25*H+6*P+22 := rfl
  have hN : N = P+2 := rfl
  exact ⟨hd.mono (by omega),hu.mono (by omega),hv.mono (by omega),
    operand_bits _ hsum (by omega),operand_bits _ hx (by omega),
    operand_bits _ hy (by omega)⟩

#print axioms inverseRoot_error
#print axioms inverseRoot_bits_of_den
#print axioms inverseRoot_bits
#print axioms inverseRoot_work_bits

end BinaryEC.ThetaBox
