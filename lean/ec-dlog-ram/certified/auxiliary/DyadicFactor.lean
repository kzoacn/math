import EntryBounds

/-!
# Dyadic rounding of Gaussian rationals

The exterior multiplier is rounded at scale 2^(P+2), with ties toward
positive infinity. The original `encode` rounds down at scale 2^(P+1).
Both codes have integer formulas for every positive common denominator,
including when one or both numerator coordinates are negative.
-/

namespace BinaryEC.ThetaBox
open Moment

/-- Integer implementation of nearest rounding for an exterior factor. -/
def factorCodeInt (P d : ℕ) (z : GaussianInt) : GaussianInt :=
  ⟨((2:ℤ)^(P+3)*z.re+d)/(2*d), ((2:ℤ)^(P+3)*z.im+d)/(2*d)⟩

/-- Integer implementation of the original downward dyadic encoding. -/
def encodeInt (P d : ℕ) (z : GaussianInt) : GaussianInt :=
  ⟨((2:ℤ)^(P+1)*z.re)/d, ((2:ℤ)^(P+1)*z.im)/d⟩

/-- The factor code already contains P+2 binary places. Only a factor
of two remains in the denominator of the final product code. -/
def productCodeInt (d : ℕ) (f z : GaussianInt) : GaussianInt :=
  ⟨(f*z).re / (2*d), (f*z).im / (2*d)⟩

/-- Nearest dyadic code with the same scale as `decode (P+1)`. -/
noncomputable def factorCode (P : ℕ) (x : GaussianQ) : GaussianInt :=
  ⟨round ((2:ℝ)^(P+2)*(embed x).re), round ((2:ℝ)^(P+2)*(embed x).im)⟩

private theorem nearest_error {t : ℝ} (ht : 0 < t) (r : ℝ) :
    |r - (round (t*r):ℝ)/t| ≤ (1/2)/t := by
  have he : r - (round (t*r):ℝ)/t = (t*r - (round (t*r):ℝ))/t := by
    rw [sub_div,mul_div_cancel_left₀ _ ht.ne']
  rw [he,abs_div,abs_of_pos ht]
  exact div_le_div_of_nonneg_right (abs_sub_round _) ht.le

theorem factorCode_error (P : ℕ) (x : Moment.GaussianQ) :
    ‖Moment.embed x - decode (P+1) (factorCode P x)‖ ≤ 1/(2:ℝ)^(P+2) := by
  let t := (2:ℝ)^(P+2)
  have ht : 0 < t := by unfold t; positivity
  have he : (2:ℂ)^(P+1+1) = (t:ℂ) := by
    rw [show t = _ from rfl, Complex.ofReal_pow, Complex.ofReal_ofNat]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [decode, he, Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  refine (add_le_add (nearest_error ht (embed x).re) (nearest_error ht (embed x).im)).trans ?_
  rw [← add_div, show (1:ℝ)/2+1/2=1 by norm_num]

/-- The same error budget for the rational approximation and its rounding
gives the tolerance required by `Cell.ValidFactors`. -/
theorem factorCode_valid {P : ℕ} {x : GaussianQ} {w : ℂ}
    (hx : ‖w - embed x‖ ≤ 1/(2:ℝ)^(P+2)) :
    ‖w - decode (P+1) (factorCode P x)‖ ≤ (2:ℝ)^(-((P+1:ℕ):ℝ)) := by
  have h := dist_triangle w (embed x) (decode (P+1) (factorCode P x))
  simp only [dist_eq_norm] at h
  refine h.trans ((add_le_add hx (factorCode_error P x)).trans ?_)
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast,
    ← add_div,pow_succ (2:ℝ) (P+1)]
  exact le_of_eq (by field_simp; ring)

section IntegerDivision

variable {x : GaussianQ} {d : ℕ} {z : GaussianInt}

private theorem cleared_coordinates {w : ℂ} (hz : (d:ℂ)*w = GaussianInt.toComplex z) :
    (d:ℝ)*w.re = z.re ∧ (d:ℝ)*w.im = z.im := by
  constructor
  · simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      GaussianInt.intCast_re] using congrArg Complex.re hz
  · simpa only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
      GaussianInt.intCast_im] using congrArg Complex.im hz

private theorem round_integer (P : ℕ) {r : ℝ} {a : ℤ} (hd : 0 < d)
    (hr : (d:ℝ)*r = a) :
    round ((2:ℝ)^(P+2)*r) = ((2:ℤ)^(P+3)*a+d)/(2*d) := by
  have hp : 0 < (2:ℤ)*d := by positivity
  have he : (((2:ℤ)*d:ℤ):ℝ) * ((2:ℝ)^(P+2)*r+1/2) =
      (((2:ℤ)^(P+3)*a+d:ℤ):ℝ) := by
    push_cast
    rw [← hr,pow_succ (2:ℝ) (P+2)]
    ring
  rw [round_eq,← Int.cast_mul_floor_div_cancel_of_pos hp,he,Int.floor_intCast]

private theorem floor_integer (P : ℕ) {r : ℝ} {a : ℤ} (hd : 0 < d)
    (hr : (d:ℝ)*r = a) :
    ⌊(2:ℝ)^(P+1)*r⌋ = ((2:ℤ)^(P+1)*a)/d := by
  have hp : (0:ℤ) < d := by exact_mod_cast hd
  have he : ((d:ℤ):ℝ) * ((2:ℝ)^(P+1)*r) = (((2:ℤ)^(P+1)*a:ℤ):ℝ) := by
    push_cast
    rw [← hr]
    ring
  rw [← Int.cast_mul_floor_div_cancel_of_pos hp,he,Int.floor_intCast]

theorem factorCode_eq_int (P : ℕ) (hd : 0 < d)
    (hz : (d:ℂ)*embed x = GaussianInt.toComplex z) :
    factorCode P x = factorCodeInt P d z := by
  obtain ⟨hr,hi⟩ := cleared_coordinates hz
  exact Zsqrtd.ext (round_integer P hd hr) (round_integer P hd hi)

theorem encode_eq_int (P : ℕ) (hd : 0 < d)
    (hz : (d:ℂ)*embed x = GaussianInt.toComplex z) :
    encode P (embed x) = encodeInt P d z := by
  obtain ⟨hr,hi⟩ := cleared_coordinates hz
  exact Zsqrtd.ext (floor_integer P hd hr) (floor_integer P hd hi)

theorem factorCodeInt_error (P : ℕ) (hd : 0 < d)
    (hz : (d:ℂ)*embed x = GaussianInt.toComplex z) :
    ‖embed x - decode (P+1) (factorCodeInt P d z)‖ ≤ 1/(2:ℝ)^(P+2) := by
  rw [← factorCode_eq_int P hd hz]
  exact factorCode_error _ _

/-- One Gaussian integer multiplication and two Euclidean divisions realize
the downward rounding of a product with a previously rounded multiplier. -/
theorem encode_product_eq_int (P : ℕ) (f : GaussianInt) {w : ℂ} (hd : 0 < d)
    (hz : (d:ℂ)*w = GaussianInt.toComplex z) :
    encode P (decode (P+1) f * w) = productCodeInt d f z := by
  have he : ((2*d:ℕ):ℂ) * ((2:ℂ)^(P+1)*(decode (P+1) f * w)) =
      GaussianInt.toComplex (f*z) := by
    rw [map_mul, ← hz,decode,pow_succ (2:ℂ) (P+1),Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  obtain ⟨hr,hi⟩ := cleared_coordinates he
  have hp : 0 < (2*d:ℕ) := by positivity
  have ht : (2:ℂ)^(P+1) = Complex.ofReal ((2:ℝ)^(P+1)) := by
    rw [Complex.ofReal_pow,Complex.ofReal_ofNat]
  rw [ht,Complex.re_ofReal_mul] at hr
  rw [ht,Complex.im_ofReal_mul] at hi
  have heq {r : ℝ} {n : ℤ} (h : ((2*d:ℕ):ℝ)*r = n) :
      ⌊r⌋ = n/(2*d) := by
    rw [← Int.natCast_mul_floor_div_cancel hp.ne', h, Int.floor_intCast,
      Nat.cast_mul, Nat.cast_ofNat]
  exact Zsqrtd.ext (heq hr) (heq hi)

end IntegerDivision

section Heights

variable {H : ℕ} {x : GaussianQ}

/-- Both codes can use the same cleared data supplied by `EntryBits`. -/
theorem EntryBits.integer_codes (hx : EntryBits H x) :
    ∃ (d : ℕ) (z : GaussianInt), 0 < d ∧ d ≤ 2^H ∧
      (d:ℂ)*embed x = GaussianInt.toComplex z ∧
      |z.re| ≤ (2:ℤ)^H ∧ |z.im| ≤ (2:ℤ)^H ∧
      ∀ P, factorCode P x = factorCodeInt P d z ∧ encode P (embed x) = encodeInt P d z := by
  obtain ⟨d,hd,hD,⟨z,hz⟩,hn⟩ := hx
  rw [← hz] at hn
  refine ⟨d,z,hd,hD,hz.symm,?_,?_,fun P =>
    ⟨factorCode_eq_int P hd hz.symm,encode_eq_int P hd hz.symm⟩⟩
  · have h : |(z.re:ℝ)| ≤ (2:ℝ)^H := by
      rw [GaussianInt.intCast_re]
      exact (Complex.abs_re_le_norm _).trans hn
    exact_mod_cast h
  · have h : |(z.im:ℝ)| ≤ (2:ℝ)^H := by
      rw [GaussianInt.intCast_im]
      exact (Complex.abs_im_le_norm _).trans hn
    exact_mod_cast h

theorem factorCode_dividend_bound (P : ℕ) {d : ℕ} {a : ℤ}
    (hd : d ≤ 2^H) (ha : |a| ≤ (2:ℤ)^H) :
    |(2:ℤ)^(P+3)*a+d| ≤ 2^(P+H+4) := by
  have hd' : |(d:ℤ)| ≤ (2:ℤ)^H := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hd
  have hu : (2:ℤ)^H ≤ 2^(P+3+H) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hv : |(2:ℤ)^(P+3)*a| ≤ 2^(P+3+H) := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^(P+3)),pow_add _ (P+3) H]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add hv (hd'.trans hu)).trans ?_)
  rw [← mul_two, ← pow_succ, show P+3+H+1 = P+H+4 by omega]

theorem EntryBits.factorCode_bound (hx : EntryBits H x) (P : ℕ) :
    |(factorCode P x).re| ≤ (2:ℤ)^(P+H+4) ∧ |(factorCode P x).im| ≤ (2:ℤ)^(P+H+4) := by
  obtain ⟨d,z,_,hd,_,hr,hi,hcodes⟩ := hx.integer_codes
  rw [(hcodes P).1]
  exact ⟨(Int.abs_ediv_le_abs _ _).trans (factorCode_dividend_bound P hd hr),
    (Int.abs_ediv_le_abs _ _).trans (factorCode_dividend_bound P hd hi)⟩

end Heights

end BinaryEC.ThetaBox
