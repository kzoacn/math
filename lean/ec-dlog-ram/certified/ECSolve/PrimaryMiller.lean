import ECSolve.PrimaryChord
import ECSolve.PrimaryNonzero
import Mathlib.Data.Nat.Size

/-!
# A deterministic logarithm on p-torsion

The binary ladder uses one doubling and one conditional addition per input
bit. A register is a point together with one field element. All ideals and
polynomials in the proof are absent from the program.
-/

namespace ECSolve.Primary

open WeierstrassCurve Affine

variable {K : Type*} [Field K] [DecidableEq K] {W : Affine K} {p n : ℕ}

abbrev Register (W : Affine K) := W.Point × K

def combine (a b : Register W) : Register W :=
  (a.1 + b.1, a.2 + b.2 + chord a.1 b.1)

def ladder (P : W.Point) : ℕ → ℕ → Register W
  | 0, _ => (0,0)
  | k+1, m =>
    let a := ladder P k (m/2)
    combine (combine a a) (if m % 2 = 0 then (0,0) else (P,0))

/-- The value of the Miller chain at a p-torsion point. Using the same
function on other points is harmless because the candidate is checked. -/
def coordinate (p : ℕ) (P : W.Point) : K := (ladder P p.size p).2

def Represents (P : W.Point) (n : ℕ) (a : Register W) : Prop :=
  a.1 = n • P ∧ Rel (pointIdeal P ^ n) (pointIdeal a.1) a.2

theorem represents_zero (P : W.Point) : Represents P 0 (0,0) := by
  simp only [Represents,zero_smul,pow_zero,pointIdeal_zero,true_and]
  exact Rel.refl _

theorem represents_one (P : W.Point) : Represents P 1 (P,0) := by
  simp only [Represents,one_smul,pow_one,true_and]
  exact Rel.refl _

variable [NeZero (2 : K)]

theorem Represents.combine {P : W.Point} {m : ℕ} {a b : Register W}
    (ha : Represents P m a) (hb : Represents P n b) :
    Represents P (m+n) (combine a b) := by
  refine ⟨by simp only [Primary.combine,ha.1,hb.1,add_nsmul],?_⟩
  rw [pow_add]
  exact (ha.2.mul hb.2).trans (chord_relation a.1 b.1)

theorem ladder_correct (P : W.Point) (k : ℕ) (hn : n < 2^k) :
    Represents P n (ladder P k n) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [show n = 0 by omega,ladder]
    exact represents_zero P
  | succ k ih =>
    rw [pow_succ] at hn
    have ha := ih (n := n/2) (by omega)
    rw [ladder]
    split
    · convert (ha.combine ha).combine (represents_zero P) using 1
      omega
    convert (ha.combine ha).combine (represents_one P) using 1
    omega

theorem coordinate_relation {P : W.Point} (hP : p • P = 0) :
    Rel (pointIdeal P ^ p) 1 (coordinate p P) := by
  obtain ⟨he,hr⟩ := ladder_correct P p.size (n := p) (Nat.size_le.mp le_rfl)
  rw [he,hP,pointIdeal_zero] at hr
  exact hr

theorem coordinate_generator {P : W.Point} (hP : p • P = 0) {f : W.CoordinateRing}
    (hf : f ≠ 0) (he : pointIdeal P^p = Ideal.span {f}) : coordinate p P = ratio f := by
  apply Rel.generator hf
  rw [← he]
  exact coordinate_relation hP

theorem coordinate_zero (p : ℕ) : coordinate p (0 : W.Point) = 0 := by
  rw [coordinate_generator (smul_zero p) one_ne_zero (by simp),ratio_one]

variable [CharP K p] {P Q : W.Point}

theorem coordinate_ne_zero (hp : p.Prime) (hΔ : W.Δ ≠ 0) (hP : p • P = 0) (hne : P ≠ 0) :
    coordinate p P ≠ 0 := by
  obtain ⟨f,hf,he⟩ := power_generator hP
  rw [coordinate_generator hP hf he]
  exact ratio_ne_zero hp hΔ hne hP hf he

theorem coordinate_add (hP : p • P = 0) (hQ : p • Q = 0) :
    coordinate p (P+Q) = coordinate p P + coordinate p Q := by
  have hPQ : p • (P+Q) = 0 := by rw [smul_add,hP,hQ,zero_add]
  obtain ⟨f,hf,he⟩ := power_generator hP
  obtain ⟨g,hg,hd⟩ := power_generator hQ
  obtain ⟨u,hu,hv⟩ := power_generator hPQ
  have h := (chord_relation P Q).pow_char p
  rw [mul_pow,he,hd,hv,Ideal.span_singleton_mul_span_singleton] at h
  have e := Rel.principal (mul_ne_zero hf hg) hu h
  rw [ratio_mul hf hg] at e
  rw [coordinate_generator hP hf he,coordinate_generator hQ hg hd,
    coordinate_generator hPQ hu hv]
  exact (sub_eq_zero.mp e.symm).symm

theorem coordinate_nsmul (hP : p • P = 0) (n : ℕ) :
    coordinate p (n • P) = (n : K) * coordinate p P := by
  induction n with
  | zero => rw [zero_smul,coordinate_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    have hn : p • (n • P) = 0 := by rw [smul_comm,hP,smul_zero]
    rw [succ_nsmul,coordinate_add hn hP,ih,Nat.cast_add_one,add_mul,one_mul]

theorem coordinate_injective (hp : p.Prime) (hΔ : W.Δ ≠ 0) (hP : p • P = 0) (hQ : p • Q = 0)
    (h : coordinate p P = coordinate p Q) : P = Q := by
  have hd : p • (P-Q) = 0 := by rw [smul_sub,hP,hQ,sub_self]
  have he := coordinate_add hd hQ
  rw [sub_add_cancel,h] at he
  by_contra hn
  apply coordinate_ne_zero hp hΔ hd (sub_ne_zero.mpr hn)
  exact add_right_cancel (he.symm.trans (zero_add _).symm)

theorem coordinate_ratio (hp : p.Prime) (hΔ : W.Δ ≠ 0) (hP : p • P = 0) (hne : P ≠ 0)
    (n : ℕ) : coordinate p (n • P) / coordinate p P = (n:K) := by
  rw [coordinate_nsmul hP,mul_div_cancel_right₀ _ (coordinate_ne_zero hp hΔ hP hne)]

end ECSolve.Primary
