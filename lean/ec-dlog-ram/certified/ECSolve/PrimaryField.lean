/-
Adapted from Kaiyi Zhang’s binary-dlog project, kzoacn/math commit
c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.
BinaryPT.ResiduesPower, BinaryPT.Residues, BinaryPT.Field.

MIT License

Copyright (c) 2026 Kaiyi Zhang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import ECSolve.TraceCRTLists
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Field.ZMod

namespace ECSolve.TraceCRT

/- BinaryPT.ResiduesPower -/

/-!
# Binary exponentiation in a uniformly bounded monoid

The loop reads bits from most significant to least significant. Its state
is the power belonging to the prefix already read. The exponent may have
exponential value, since the loop count is exactly its binary length.
-/

namespace BinaryPT.P

private theorem binary_step {A : Type} [Monoid A] (x : A) (n k : ℕ) :
    let u := x ^ (n >>> (k + 1))
    (if n.testBit k then u * u * x else u * u) = x ^ (n >>> k) := by
  dsimp only
  simp only [Nat.shiftRight_succ, Nat.testBit_eq_decide_div_mod_eq,
    ← Nat.shiftRight_eq_div_pow, decide_eq_true_eq, ← sq, ← pow_mul']
  split
  next h =>
    rw [← pow_succ, ← h, Nat.div_add_mod]
  next h =>
    congr 1
    omega

variable {I : Type} {X : I → Tree} {A : I → Type} [∀ i, Pack (A i)]
  {x : ∀ i, A i}

/-- Repeated squaring with a polynomial bound on every accumulator. -/
theorem monoidPow [∀ i, Monoid (A i)] {n : I → ℕ}
    (hOne : P X (fun i => (1 : A i)))
    (hMul : PF₂ X (fun i (u v : A i) => u * v)) (hB : Bounded X A)
    (hx : P X x) (hn : P X n) : P X (fun i => x i ^ n i) := by
  let st := fun i (j : ℕ) => x i ^ (n i >>> ((n i).size - j))
  obtain ⟨k, hk⟩ := hB
  refine (hn.size.loop (A := fun i _ => A i) hn.bitSize st
    ⟨k, fun i _ _ => hk i _⟩ ?_ ?_).congr ?_
  · apply hOne.congr
    intro i
    unfold st
    rw [Nat.sub_zero, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_of_lt (Nat.lt_size_self _), pow_zero]
  · intro J Y σ hs j hj hjp hu
    have hbit := (hn.pull hs).testBit ((hn.size.pull hs).nsub hjp.succ)
    have hsq := hMul hs hu hu
    apply (hbit.bite (hMul hs hsq (hx.pull hs)) hsq).congr
    intro t
    have he : (n (σ t)).size - j t = (n (σ t)).size - (j t + 1) + 1 := by
      have := hj t
      omega
    unfold st
    rw [he]
    exact binary_step _ _ _
  · intro i
    unfold st
    rw [Nat.sub_self, Nat.shiftRight_zero]

/-- Signed exponentiation is natural exponentiation followed, if needed,
by inversion. This also works with the total inverse on a field. -/
theorem groupZPow [∀ i, DivInvMonoid (A i)] {n : I → ℤ}
    (hOne : P X (fun i => (1 : A i)))
    (hMul : PF₂ X (fun i (u v : A i) => u * v))
    (hInv : PF X (fun i (u : A i) => u⁻¹)) (hB : Bounded X A)
    (hx : P X x) (hn : P X n) : P X (fun i => x i ^ n i) := by
  have hu := monoidPow hOne hMul hB hx hn.natAbs
  apply (hn.isNeg.ite (hInv.apply hu) hu).congr
  intro i
  cases n i with
  | ofNat a => exact (zpow_natCast (x i) a).symm
  | negSucc a =>
    rw [if_pos (show Int.negSucc a < 0 by omega), zpow_negSucc]
    rfl

end BinaryPT.P

/- BinaryPT.Residues -/

/-!
# Uniform arithmetic on residues with a binary modulus

A residue is stored by its least natural representative. For a positive
modulus its code fits within the width of the modulus, including for the
trivial ring. Inversion agrees with Mathlib on every input, including
nonunits in composite rings.
-/

namespace BinaryPT

variable {I : Type} {X : I → Tree} {m n a : I → ℕ}
  {x y : ∀ i, ZMod (m i)}

theorem width_encode_zmod_le {k : ℕ} [NeZero k] (z : ZMod k) :
    (encode z).width ≤ (encode k).width :=
  Nat.succ_le_succ (Nat.size_le_size (ZMod.val_le z))

theorem Bounded.zmod [∀ i, NeZero (m i)] (hm : P X m) :
    Bounded X (fun i => ZMod (m i)) := by
  obtain ⟨k,hk⟩ := hm.width
  exact ⟨k, fun i z => (width_encode_zmod_le z).trans (hk i)⟩

namespace P

theorem zval (hx : P X x) : P X (fun i => (x i).val) := hx

theorem znatCast (hm : P X m) (ha : P X a) :
    P X (fun i => (a i : ZMod (m i))) := by
  apply (ha.nmod hm).of_encode
  intro i
  rw [encode_zmod, ZMod.val_natCast, encode_nat]

theorem zzero (hm : P X m) : P X (fun i => (0 : ZMod (m i))) :=
  (hm.znatCast (P.const X 0)).congr fun _ => Nat.cast_zero

theorem zone (hm : P X m) : P X (fun i => (1 : ZMod (m i))) :=
  (hm.znatCast (P.const X 1)).congr fun _ => Nat.cast_one

theorem zmul (hm : P X m) (hx : P X x) (hy : P X y) :
    P X (fun i => x i * y i) := by
  apply ((hx.zval.nmul hy.zval).nmod hm).of_encode
  intro i
  rw [encode_zmod, ZMod.val_mul, encode_nat]

theorem zmulFn (hm : P X m) : PF₂ X (fun i (u v : ZMod (m i)) => u * v) := by
  intro J Y σ hs u v hu hv
  exact (hm.pull hs).zmul hu hv

theorem znsmul (hm : P X m) (ha : P X a) (hx : P X x) :
    P X (fun i => a i • x i) :=
  (hm.zmul (hm.znatCast ha) hx).congr fun _ => (nsmul_eq_mul _ _).symm

variable [∀ i, NeZero (m i)]

theorem zadd (hm : P X m) (hx : P X x) (hy : P X y) :
    P X (fun i => x i + y i) := by
  apply ((hx.zval.nadd hy.zval).nmod hm).of_encode
  intro i
  rw [encode_zmod, ZMod.val_add, encode_nat]

theorem zneg (hm : P X m) (hx : P X x) : P X (fun i => -x i) := by
  apply (hm.znatCast (hm.nsub hx.zval)).congr
  intro i
  rw [Nat.cast_sub (ZMod.val_le _), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]

theorem zsub (hm : P X m) (hx : P X x) (hy : P X y) :
    P X (fun i => x i - y i) :=
  (hm.zadd hx (hm.zneg hy)).congr fun _ => (sub_eq_add_neg _ _).symm

theorem zintCast {z : I → ℤ} (hm : P X m) (hz : P X z) :
    P X (fun i => (z i : ZMod (m i))) := by
  have hu := hm.znatCast hz.natAbs
  apply (hz.isNeg.ite (hm.zneg hu) hu).congr
  intro i
  split
  next h =>
    rw [← Int.cast_natCast, ← Int.cast_neg, show -((z i).natAbs : ℤ) = z i by omega]
  next h => rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega : 0 ≤ z i)]

private theorem inv_eq_gcdA {k : ℕ} [NeZero k] (z : ZMod k) :
    ((z.val.gcdA k : ℤ) : ZMod k) = z⁻¹ := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ _ => rfl

theorem zinv (hm : P X m) (hx : P X x) : P X (fun i => (x i)⁻¹) :=
  (hm.zintCast (hx.zval.gcdA hm)).congr fun _ => inv_eq_gcdA _

theorem zcast (hn : P X n) (hx : P X x) :
    P X (fun i => (ZMod.cast (x i) : ZMod (n i))) :=
  (hn.znatCast hx.zval).congr fun _ => (ZMod.cast_eq_val _).symm

theorem zcastHom (hn : P X n) (hx : P X x) (hd : ∀ i, n i ∣ m i) :
    P X (fun i => ZMod.castHom (hd i) (ZMod (n i)) (x i)) :=
  hn.zcast hx

theorem zunit [∀ i, Decidable (IsUnit (x i))] (hm : P X m) (hx : P X x) :
    P X (fun i => decide (IsUnit (x i))) := by
  apply ((hx.zval.gcd hm).eq (P.const X 1)).congr
  intro i
  apply decide_eq_decide.mpr
  exact (ZMod.isUnit_iff_coprime (x i).val (m i)).symm.trans
    (by rw [ZMod.natCast_zmod_val])

theorem zsmul {z : I → ℤ} (hm : P X m) (hz : P X z) (hx : P X x) :
    P X (fun i => z i • x i) :=
  (hm.zmul (hm.zintCast hz) hx).congr fun _ => (zsmul_eq_mul _ _).symm

theorem zaddFn (hm : P X m) : PF₂ X (fun i (u v : ZMod (m i)) => u + v) := by
  intro J Y σ hs u v hu hv
  exact (hm.pull hs).zadd hu hv

theorem znegFn (hm : P X m) : PF X (fun i (u : ZMod (m i)) => -u) := by
  intro J Y σ hs u hu
  exact (hm.pull hs).zneg hu

theorem zinvFn (hm : P X m) : PF X (fun i (u : ZMod (m i)) => u⁻¹) := by
  intro J Y σ hs u hu
  exact (hm.pull hs).zinv hu

theorem zpow (hm : P X m) (hx : P X x) (hn : P X n) :
    P X (fun i => x i ^ n i) :=
  monoidPow hm.zone hm.zmulFn (Bounded.zmod hm) hx hn

variable {xs : ∀ i, List (ZMod (m i))}

theorem zsum (hm : P X m) (hxs : P X xs) : P X (fun i => (xs i).sum) :=
  hxs.sum_bounded hm.zzero hm.zaddFn (Bounded.zmod hm)

theorem zprod (hm : P X m) (hxs : P X xs) : P X (fun i => (xs i).prod) :=
  hxs.prod_bounded hm.zone hm.zmulFn (Bounded.zmod hm)

end P
end BinaryPT

/- BinaryPT.Field -/

/-!
# Uniform arithmetic in families of fields

The representation may vary with the input. The bounds and programs
for each operation are uniform over all inputs and reindexings.
No enumeration of the field is required.
-/

namespace BinaryPT

variable {I J : Type} {X : I → Tree} {Y : J → Tree} {σ : J → I}

/-- Arithmetic and representation certificates for a family of fields. -/
structure PField (X : I → Tree) (K : I → Type) [∀ i, Field (K i)] [∀ i, Pack (K i)] : Prop where
  bounded : Bounded X K
  faithful : ∀ i, FaithfulPack (K i)
  zero : P X (fun i => (0 : K i))
  one : P X (fun i => (1 : K i))
  addFn : PF₂ X (fun i (x y : K i) => x + y)
  mulFn : PF₂ X (fun i (x y : K i) => x * y)
  negFn : PF X (fun i (x : K i) => -x)
  invFn : PF X (fun i (x : K i) => x⁻¹)

namespace PField

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    {x y : ∀ i, K i}

theorem pull (h : PField X K) (s : Sub X Y σ) : PField Y (fun j => K (σ j)) where
  bounded := h.bounded.pull s
  faithful j := h.faithful (σ j)
  zero := h.zero.pull s
  one := h.one.pull s
  addFn := fun {_ _ _} t {_ _} hx hy => h.addFn (s.trans t) hx hy
  mulFn := fun {_ _ _} t {_ _} hx hy => h.mulFn (s.trans t) hx hy
  negFn := fun {_ _ _} t {_} hx => h.negFn (s.trans t) hx
  invFn := fun {_ _ _} t {_} hx => h.invFn (s.trans t) hx

theorem reindex (h : PField X K) (σ : J → I) :
    PField (fun j => X (σ j)) (fun j => K (σ j)) :=
  h.pull (.reindex X σ)

theorem restrict (h : PField X K) (p : I → Prop) :
    PField (fun j : Subtype p => X j.val) (fun j => K j.val) :=
  h.reindex Subtype.val

theorem add (h : PField X K) (hx : P X x) (hy : P X y) :
    P X (fun i => x i + y i) :=
  h.addFn (.self X) hx hy

theorem mul (h : PField X K) (hx : P X x) (hy : P X y) :
    P X (fun i => x i * y i) :=
  h.mulFn (.self X) hx hy

theorem neg (h : PField X K) (hx : P X x) : P X (fun i => -x i) :=
  h.negFn (.self X) hx

theorem inv (h : PField X K) (hx : P X x) : P X (fun i => (x i)⁻¹) :=
  h.invFn (.self X) hx

theorem sub (h : PField X K) (hx : P X x) (hy : P X y) :
    P X (fun i => x i - y i) :=
  (h.add hx (h.neg hy)).congr fun _ => (sub_eq_add_neg _ _).symm

theorem div (h : PField X K) (hx : P X x) (hy : P X y) :
    P X (fun i => x i / y i) :=
  (h.mul hx (h.inv hy)).congr fun _ => (div_eq_mul_inv _ _).symm

theorem eq [∀ i, DecidableEq (K i)] (h : PField X K) (hx : P X x) (hy : P X y) :
    P X (fun i => decide (x i = y i)) := by
  have := h.faithful
  exact hx.eq hy

theorem isZero [∀ i, DecidableEq (K i)] (h : PField X K) (hx : P X x) :
    P X (fun i => decide (x i = 0)) :=
  h.eq hx h.zero

theorem pow {n : I → ℕ} (h : PField X K) (hx : P X x) (hn : P X n) :
    P X (fun i => x i ^ n i) :=
  P.monoidPow h.one h.mulFn h.bounded hx hn

theorem zpow {n : I → ℤ} (h : PField X K) (hx : P X x) (hn : P X n) :
    P X (fun i => x i ^ n i) :=
  P.groupZPow h.one h.mulFn h.invFn h.bounded hx hn

theorem sum {xs : ∀ i, List (K i)} (h : PField X K) (hxs : P X xs) :
    P X (fun i => (xs i).sum) :=
  hxs.sum_bounded h.zero h.addFn h.bounded

theorem prod {xs : ∀ i, List (K i)} (h : PField X K) (hxs : P X xs) :
    P X (fun i => (xs i).prod) :=
  hxs.prod_bounded h.one h.mulFn h.bounded

/-- The prime can vary with the input. Only its binary digits are needed. -/
theorem zmod {p : I → ℕ} [∀ i, Fact (p i).Prime] (hp : P X p) :
    PField X (fun i => ZMod (p i)) where
  bounded := Bounded.zmod hp
  faithful _ := inferInstance
  zero := hp.zzero
  one := hp.zone
  addFn := hp.zaddFn
  mulFn := hp.zmulFn
  negFn := hp.znegFn
  invFn := hp.zinvFn

theorem zmodTwo (X : I → Tree) : PField X (fun _ => ZMod 2) :=
  zmod (P.const X 2)

end PField

namespace P

variable {A : I → Type} [∀ i, Pack (A i)] {x : ∀ i, A i}

/-- The multiplicative presentation of an additive monoid uses the original
encoding. This instance is local to the scalar multiplication proofs. -/
local instance {B : Type} [Pack B] : Pack (Multiplicative B) := ⟨fun u => encode u.toAdd⟩

/-- Binary double and add with a uniform width bound on the accumulator. -/
theorem addMonoidNSMul [∀ i, AddMonoid (A i)] {n : I → ℕ}
    (hZero : P X (fun i => (0 : A i)))
    (hAdd : PF₂ X (fun i (u v : A i) => u + v)) (hB : Bounded X A)
    (hn : P X n) (hx : P X x) : P X (fun i => n i • x i) :=
  monoidPow (A := fun i => Multiplicative (A i)) (x := fun i => Multiplicative.ofAdd (x i))
    hZero hAdd hB hx hn

/-- The signed variant also applies when only a subtraction monoid is given. -/
theorem addGroupZSMul [∀ i, SubNegMonoid (A i)] {n : I → ℤ}
    (hZero : P X (fun i => (0 : A i)))
    (hAdd : PF₂ X (fun i (u v : A i) => u + v))
    (hNeg : PF X (fun i (u : A i) => -u)) (hB : Bounded X A)
    (hn : P X n) (hx : P X x) : P X (fun i => n i • x i) :=
  groupZPow (A := fun i => Multiplicative (A i)) (x := fun i => Multiplicative.ofAdd (x i))
    hZero hAdd hNeg hB hx hn

end P

namespace PField

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    {x : ∀ i, K i}

theorem nsmul {n : I → ℕ} (h : PField X K) (hn : P X n) (hx : P X x) :
    P X (fun i => n i • x i) :=
  P.addMonoidNSMul h.zero h.addFn h.bounded hn hx

theorem zsmul {n : I → ℤ} (h : PField X K) (hn : P X n) (hx : P X x) :
    P X (fun i => n i • x i) :=
  P.addGroupZSMul h.zero h.addFn h.negFn h.bounded hn hx

theorem natCast {n : I → ℕ} (h : PField X K) (hn : P X n) :
    P X (fun i => (n i : K i)) :=
  (h.nsmul hn h.one).congr fun _ => by rw [nsmul_eq_mul, mul_one]

theorem intCast {n : I → ℤ} (h : PField X K) (hn : P X n) :
    P X (fun i => (n i : K i)) :=
  (h.zsmul hn h.one).congr fun _ => by rw [zsmul_eq_mul, mul_one]

end PField
end BinaryPT

end ECSolve.TraceCRT
