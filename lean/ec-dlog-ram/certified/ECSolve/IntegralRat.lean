import ECSolve.TraceCRTLists
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor

/-!
# Uniform binary programs for exact rational arithmetic

The code of a rational is its reduced signed numerator and positive
natural denominator. The programs construct the reduced code using
integer arithmetic and gcd, including the total division convention at
zero. No arithmetic primitive for rationals is required.
-/

namespace ECSolve.Integral

open ECSolve.TraceCRT.BinaryPT

instance : Pack ℚ := ⟨fun q => encode (q.num, q.den)⟩

instance : FaithfulPack ℚ where
  inj := by
    intro q r h
    have h' : (q.num, q.den) = (r.num, r.den) := encode_injective h
    exact Rat.ext (Prod.mk.inj h').1 (Prod.mk.inj h').2

theorem width_encode_rat (q : ℚ) :
    (encode q).width = (encode q.num).width + (encode q.den).width + 1 := rfl

theorem width_nat_of_bound {n H : ℕ} (hn : n ≤ 2^H) : (encode n).width ≤ H+2 := by
  have he : n < 2^(H+1) := hn.trans_lt (by rw [pow_succ]; have := Nat.two_pow_pos H; omega)
  rw [width_encode_nat]
  exact Nat.succ_le_succ (Nat.size_le.mpr he)

theorem width_int_of_bound {z : ℤ} {H : ℕ} (hz : |z| ≤ (2 : ℤ)^H) :
    (encode z).width ≤ H+5 := by
  have he : z.natAbs ≤ 2^H := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    exact_mod_cast hz
  have hm := width_nat_of_bound he
  rw [width_encode_nat] at hm
  rw [width_encode_int]
  have := Bool.toNat_le (decide (z < 0))
  omega

theorem width_rat_of_bound {q : ℚ} {H : ℕ}
    (hn : |q.num| ≤ (2 : ℤ)^H) (hd : q.den ≤ 2^H) :
    (encode q).width ≤ (H+5)+(H+2)+1 := by
  rw [width_encode_rat]
  exact Nat.succ_le_succ (Nat.add_le_add (width_int_of_bound hn) (width_nat_of_bound hd))

end ECSolve.Integral

namespace ECSolve.TraceCRT.BinaryPT.P

variable {I : Type} {X : I → Tree} {a b : I → ℤ} {n : I → ℕ} {q r : I → ℚ}

theorem qnum (hq : P X q) : P X (fun i => (q i).num) :=
  P.of_raw hq.raw.left

theorem qden (hq : P X q) : P X (fun i => (q i).den) :=
  P.of_raw hq.raw.right

theorem qmake (hn : P X (fun i => (q i).num)) (hd : P X (fun i => (q i).den)) :
    P X q := hn.pair hd

theorem qmk (ha : P X a) (hn : P X n) : P X (fun i => mkRat (a i) (n i)) := by
  have h := hn.gcd ha.natAbs
  have hz := hn.eq (P.const X 0)
  refine qmake ?_ ?_
  · exact (hz.ite (P.const X (0 : ℤ)) (ha.idivNat h)).congr fun _ =>
      (Rat.num_mkRat _ _).symm
  · exact (hz.ite (P.const X 1) (hn.ndiv h)).congr fun _ => (Rat.den_mkRat _ _).symm

theorem isign (ha : P X a) : P X (fun i => (a i).sign) := by
  have h := (ha.eq (P.const X (0 : ℤ))).ite (P.const X (0 : ℤ)) (P.const X (1 : ℤ))
  apply (ha.isNeg.ite (P.const X (-1 : ℤ)) h).congr
  intro i
  split
  next hn => exact (Int.sign_eq_neg_one_of_neg hn).symm
  next hn =>
    split
    next hz => simp [hz]
    next hz => exact (Int.sign_eq_one_of_pos (by omega)).symm

theorem qdivInt (ha : P X a) (hb : P X b) : P X (fun i => Rat.divInt (a i) (b i)) := by
  have hg := hb.natAbs.gcd ha.natAbs
  refine qmake ?_ ?_
  · exact ((hb.isign.imul ha).idivNat hg).congr fun _ => (Rat.num_divInt _ _).symm
  · exact ((hb.eq (P.const X (0 : ℤ))).ite (P.const X 1)
      (hb.natAbs.ndiv hg)).congr fun _ => (Rat.den_divInt _ _).symm

theorem qnat (hn : P X n) : P X (fun i => (n i : ℚ)) :=
  (hn.intCast.qdivInt (P.const X (1 : ℤ))).congr fun _ => (Rat.natCast_eq_divInt _).symm

theorem qint (ha : P X a) : P X (fun i => (a i : ℚ)) :=
  (ha.qdivInt (P.const X (1 : ℤ))).congr fun _ => (Rat.intCast_eq_divInt _).symm

theorem qadd (hq : P X q) (hr : P X r) : P X (fun i => q i + r i) :=
  (((hq.qnum.imul hr.qden.intCast).iadd (hr.qnum.imul hq.qden.intCast)).qmk
    (hq.qden.nmul hr.qden)).congr fun _ => (Rat.add_def' _ _).symm

theorem qsub (hq : P X q) (hr : P X r) : P X (fun i => q i - r i) :=
  (((hq.qnum.imul hr.qden.intCast).isub (hr.qnum.imul hq.qden.intCast)).qmk
    (hq.qden.nmul hr.qden)).congr fun _ => (Rat.sub_def' _ _).symm

theorem qmul (hq : P X q) (hr : P X r) : P X (fun i => q i * r i) :=
  ((hq.qnum.imul hr.qnum).qmk (hq.qden.nmul hr.qden)).congr fun _ => (Rat.mul_def' _ _).symm

theorem qdiv (hq : P X q) (hr : P X r) : P X (fun i => q i / r i) :=
  ((hq.qnum.imul hr.qden.intCast).qdivInt (hq.qden.intCast.imul hr.qnum)).congr fun _ =>
    (Rat.div_def' _ _).symm

theorem qneg (hq : P X q) : P X (fun i => -q i) :=
  (hq.qnum.ineg.qdivInt hq.qden.intCast).congr fun _ => (Rat.neg_def _).symm

theorem qinv (hq : P X q) : P X (fun i => (q i)⁻¹) :=
  (hq.qden.intCast.qdivInt hq.qnum).congr fun _ => (Rat.inv_def _).symm

theorem qpow (hq : P X q) (hn : P X n) (hs : Small X n) : P X (fun i => q i ^ n i) :=
  ((hq.qnum.ipow hn hs).qmk (hq.qden.npow hn hs)).congr fun _ => (Rat.pow_eq_mkRat _ _).symm

theorem qlt (hq : P X q) (hr : P X r) : P X (fun i => decide (q i < r i)) :=
  ((hq.qnum.imul hr.qden.intCast).ilt (hr.qnum.imul hq.qden.intCast)).congr fun _ =>
    by simp only [Rat.lt_iff]

theorem qle (hq : P X q) (hr : P X r) : P X (fun i => decide (q i ≤ r i)) :=
  ((hq.qnum.imul hr.qden.intCast).ile (hr.qnum.imul hq.qden.intCast)).congr fun _ =>
    by simp only [Rat.le_iff]

theorem qfloor (hq : P X q) : P X (fun i => ⌊q i⌋) :=
  (hq.qnum.idivNat hq.qden).congr fun _ => Rat.floor_def'.symm

theorem qceil (hq : P X q) : P X (fun i => ⌈q i⌉) :=
  hq.qneg.qfloor.ineg.congr fun _ => by rw [Int.floor_neg, neg_neg]

end ECSolve.TraceCRT.BinaryPT.P
