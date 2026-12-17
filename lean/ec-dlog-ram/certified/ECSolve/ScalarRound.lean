import ECSolve.ScalarFrequency
import Mathlib.Data.Complex.BigOperators

/-!
# Integer decoding of absolute-error approximations

The inverse Fourier transform is accumulated in a single integer
numerator. The final operation uses signed Euclidean division. The
complex quantities below specify its accuracy and are absent from
the computation.
-/

namespace ECSolve.Scalar

open Finset ECIdentity

variable {ℓ d L : ℕ}

theorem dyadic_re (r : ℕ) (v : ℤ × ℤ) : (dyadic r v).re = (v.1 : ℝ) / 2^r := by
  unfold dyadic
  rw [show (2 : ℂ)^r = ((2^r : ℝ) : ℂ) by simp, Complex.div_ofReal_re]
  simp

theorem dyadic_im (r : ℕ) (v : ℤ × ℤ) : (dyadic r v).im = (v.2 : ℝ) / 2^r := by
  unfold dyadic
  rw [show (2 : ℂ)^r = ((2^r : ℝ) : ℂ) by simp, Complex.div_ofReal_im]
  simp

def realProduct (a : ℤ) (u v : ℤ × ℤ) : ℤ := a * (u.1 * v.1 - u.2 * v.2)

theorem realProduct_eq (a : ℤ) (u v : ℤ × ℤ) (r s : ℕ) :
    ((a : ℂ) * dyadic r u * dyadic s v).re =
      (realProduct a u v : ℝ) / ((2^(r+s) : ℕ) : ℝ) := by
  simp only [realProduct, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, dyadic_re, dyadic_im, Int.cast_mul, Int.cast_sub]
  push_cast
  rw [pow_add]
  ring

structure Responses where
  roots : ℕ → ℕ → ℤ × ℤ
  phase : ℕ → ℤ × ℤ

namespace Responses

variable (T : Responses)

def numerator (g : ZMod ℓ) : ℤ :=
  ∑ h ∈ range (ℓ-1), ∑ j ∈ range (ℓ-1),
    realProduct (Fourier.representatives g j) (T.roots h j) (T.phase h)

def denominator (ℓ r s : ℕ) : ℕ := 2^(r+s) * (ℓ-1)

def decode (g : ZMod ℓ) (r s : ℕ) : ZMod ℓ :=
  let m := denominator ℓ r s
  ((2 * T.numerator g + m) / ((2*m : ℕ) : ℤ) : ℤ)

noncomputable def left (g : ZMod ℓ) (r h : ℕ) : ℂ :=
  ∑ j ∈ range (ℓ-1), (Fourier.representatives g j : ℂ) * dyadic r (T.roots h j)

noncomputable def right (s h : ℕ) : ℂ := dyadic s (T.phase h)

theorem mean (g : ZMod ℓ) (r s : ℕ) :
    (Fourier.average (ℓ-1) (T.left g r) (T.right s)).re =
      (T.numerator g : ℝ) / (denominator ℓ r s : ℝ) := by
  rw [Fourier.average, Complex.div_natCast_re, denominator, Nat.cast_mul, div_mul_eq_div_div]
  congr 1
  simp only [numerator, left, right, sum_mul, Complex.re_sum, realProduct_eq, Int.cast_sum,
    div_eq_mul_inv]

theorem decode_eq (hℓ : 1 < ℓ) (g : ZMod ℓ) (r s : ℕ) :
    T.decode g r s = (round (Fourier.average (ℓ-1) (T.left g r) (T.right s)).re : ZMod ℓ) := by
  have hm : 0 < denominator ℓ r s := Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt hℓ)
  rw [T.mean, ExactNode.round_fraction _ hm]
  rfl

end Responses

def phaseBits (ℓ L d : ℕ) := Fourier.precision ℓ L d

def rootBits (ℓ L d : ℕ) := phaseBits ℓ L d + 2 * Nat.clog 2 ℓ + 4

namespace Domain

variable {σ β : Type*} (B : Domain σ d)

def query (f : (σ → ℤ) → ℤ) (ℓ L : ℕ) (run : Solver) : Responses where
  roots h j := run (negative ℓ h j) (rootBits ℓ L d)
  phase h := run (B.positive f ℓ h) (phaseBits ℓ L d)

def Accurate (f : (σ → ℤ) → ℤ) (ℓ L : ℕ) (T : Responses) : Prop :=
  (∀ h < ℓ-1, ∀ j < ℓ-1,
    (negative ℓ h j).Accurate (rootBits ℓ L d) (T.roots h j)) ∧
  (∀ h < ℓ-1, (B.positive f ℓ h).Accurate (phaseBits ℓ L d) (T.phase h))

theorem query_accurate (f : (σ → ℤ) → ℤ) (hℓ : 1 < ℓ) (L : ℕ) {run : Solver} (hv : Valid run) :
    B.Accurate f ℓ L (B.query f ℓ L run) :=
  ⟨fun _ _ _ _ => hv _ _ (Nat.sub_pos_of_lt hℓ),
   fun _ _ => hv _ _ (show 0 < 2*(ℓ-1) by omega)⟩

theorem left_error [Fact ℓ.Prime] {f : (σ → ℤ) → ℤ} {T : Responses}
    (ht : B.Accurate f ℓ L T) (g : ZMod ℓ) {h : ℕ} (hh : h < ℓ - 1) :
    ‖T.left g (rootBits ℓ L d + 2) h -
      Fourier.weight (ℓ-1) (ExactNode.root ℓ) (Fourier.representatives g) h‖ ≤
      Fourier.tolerance ℓ L d := by
  apply Fourier.weight_error (h := h) (Nat.sub_le ℓ 1)
  · intro j _
    unfold Fourier.representatives
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (g^j).val_lt.le
  · intro j hj
    rw [← negative_total (Fact.out : ℓ.Prime).one_lt]
    exact ht.1 h hh j hj

variable [Fintype σ] [DecidableEq σ] [Fintype β]

theorem decode_product [Fact ℓ.Prime] {g : ZMod ℓ} (hg : IsPrimitiveRoot g (ℓ-1))
    {b : β → ZMod ℓ} {a : β → ℕ} {p : β → (σ → ℤ) → ℤ}
    (hp : B.Quadratic (ExactNode.combined a p)) (ha : ∀ i, b i = g ^ a i)
    (hw : ∀ i, B.len i ≤ L) {T : Responses} (ht : B.Accurate (ExactNode.combined a p) ℓ L T) :
    T.decode g (rootBits ℓ L d + 2) (phaseBits ℓ L d + 2) =
      ∑ z ∈ B.box, ∏ i, b i ^ p i z := by
  have hℓ := (Fact.out : ℓ.Prime).one_lt
  rw [T.decode_eq hℓ]
  have hc : B.box.card ≤ (2 * L)^d :=
    B.card_le (fun i => (hw i).trans (by omega))
  refine Fourier.recover_prime (P := ExactNode.combined a p) (ExactNode.root_primitive ℓ) hg
    univ b a p (fun i _ => ha i) (fun _ _ => rfl) hc (fun _ hh => B.left_error ht g hh) ?_
  intro h hh
  rw [← B.positive_total hp hℓ h]
  exact ht.2 h hh

end Domain
end ECSolve.Scalar
