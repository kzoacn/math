/-
Adapted from Kaiyi Zhang’s binary-dlog project, kzoacn/math commit
c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.
BinaryCircle.VectorField, BinaryCircle.RabinModulus.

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

import ECSolve.PrimaryDense
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.FieldTheory.Finite.Basic

namespace ECSolve.TraceCRT

/- BinaryCircle.VectorField -/

/-!
# Executable finite extensions in an arbitrary polynomial basis

The modulus is an ascending coefficient list. All arithmetic acts on
stored vectors of exactly d entries. Products use dense convolution and
long division, and inversion uses binary powering with exponent |k|^d−2.
The quotient field and polynomial interpretation enter proofs only.
-/

namespace BinaryCircle.VectorField

open Polynomial BinaryTwo.Synthetic

variable {k : Type*} {cs : List k} {d : ℕ}

/-- A vector indexed by the chosen modulus and dimension. -/
structure E (cs : List k) (d : ℕ) where
  data : Vector k d
  deriving DecidableEq

def ofFn (cs : List k) (v : Fin d → k) : E cs d := ⟨Vector.ofFn v⟩

def E.coeffs (x : E cs d) (i : Fin d) : k := x.data[i.val]

@[simp] theorem coeffs_ofFn (cs : List k) (v : Fin d → k) (i : Fin d) :
    (ofFn cs v).coeffs i = v i := by simp [E.coeffs,ofFn]

@[ext] theorem E.ext {x y : E cs d} (h : ∀ i, x.coeffs i = y.coeffs i) : x = y := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  exact congrArg E.mk (Vector.ext fun i hi => h ⟨i,hi⟩)

def coordinates (cs : List k) (d : ℕ) : E cs d ≃ (Fin d → k) where
  toFun := E.coeffs
  invFun := ofFn cs
  left_inv _ := E.ext fun i => coeffs_ofFn _ _ i
  right_inv _ := funext fun i => coeffs_ofFn _ _ i

instance [Fintype k] : Fintype (E cs d) :=
  Fintype.ofEquiv (Fin d → k) (coordinates cs d).symm

theorem card [Fintype k] (cs : List k) (d : ℕ) :
    Fintype.card (E cs d) = Fintype.card k ^ d := by
  rw [Fintype.card_congr (coordinates cs d),Fintype.card_fun,Fintype.card_fin]

variable [Field k]

def constant (cs : List k) (d : ℕ) (a : k) : E cs d :=
  ofFn cs fun i => if i.val = 0 then a else 0

instance : Zero (E cs d) := ⟨ofFn cs fun _ => 0⟩
instance : One (E cs d) := ⟨constant cs d 1⟩
instance : Neg (E cs d) := ⟨fun x => ofFn cs fun i => -x.coeffs i⟩
instance : Add (E cs d) := ⟨fun x y => ofFn cs fun i => x.coeffs i + y.coeffs i⟩

/-- Pad or truncate a coefficient list. -/
def ofList (cs : List k) (d : ℕ) (v : List k) : E cs d :=
  let data := v.toArray
  ofFn cs fun i => (data[i.val]?).getD 0

/-- Convert a vector to its formal polynomial. Used only in proofs. -/
noncomputable def repr (x : E cs d) : k[X] := poly (List.ofFn x.coeffs)

/-- Canonical value in the abstract quotient. -/
noncomputable def value (x : E cs d) : AdjoinRoot (poly cs) :=
  AdjoinRoot.mk (poly cs) (repr x)

theorem repr_coeff (x : E cs d) (i : ℕ) :
    (repr x).coeff i = if h : i < d then x.coeffs ⟨i,h⟩ else 0 := by
  rw [repr,coeff_poly,List.getElem?_ofFn]
  split <;> rfl

theorem repr_degree (hd : 0 < d) (x : E cs d) : (repr x).natDegree < d := by
  by_cases h : repr x = 0
  · simpa [h]
  by_contra hn
  apply leadingCoeff_ne_zero.mpr h
  rw [← coeff_natDegree,repr_coeff,dif_neg hn]

theorem repr_ofList (v : List k) (hv : (poly v).natDegree < d) :
    repr (ofList cs d v) = poly v := by
  ext i
  rw [repr_coeff]
  split
  · simp [ofList,coeff_poly]
  · rename_i h
    exact (coeff_eq_zero_of_natDegree_lt (hv.trans_le (le_of_not_gt h))).symm

theorem repr_injective (cs : List k) (d : ℕ) :
    Function.Injective (repr (cs:=cs) (d:=d)) := by
  intro x y h
  apply E.ext
  intro i
  have hc := congrArg (fun p : k[X] => p.coeff i.val) h
  simpa only [repr_coeff,dif_pos i.isLt] using hc

theorem value_zero : value (0 : E cs d) = 0 := by
  have h : repr (0 : E cs d) = 0 := by
    ext i
    change (repr (ofFn cs (fun _ : Fin d => (0:k)))).coeff i = _
    simp [repr_coeff]
  rw [value,h,map_zero]

theorem value_add (x y : E cs d) : value (x+y) = value x + value y := by
  have h : repr (x+y) = repr x + repr y := by
    ext i
    change (repr (ofFn cs fun j : Fin d => x.coeffs j + y.coeffs j)).coeff i = _
    simp only [repr_coeff,coeff_add,coeffs_ofFn]
    split <;> simp
  rw [value,h,map_add]
  rfl

theorem value_neg (x : E cs d) : value (-x) = -value x := by
  have h : repr (-x) = -repr x := by
    ext i
    change (repr (ofFn cs fun j : Fin d => -x.coeffs j)).coeff i = _
    simp only [repr_coeff,coeff_neg,coeffs_ofFn]
    split <;> simp
  rw [value,h,map_neg]
  rfl

theorem value_constant (hd : 0 < d) (cs : List k) (a : k) :
    value (constant cs d a) = AdjoinRoot.of (poly cs) a := by
  have h : repr (constant cs d a) = C a := by
    ext i
    rw [repr_coeff,coeff_C]
    split
    · simp [constant]
    · have hi : i ≠ 0 := by omega
      simp [hi]
  rw [value,h,AdjoinRoot.mk_C]

theorem value_one (hd : 0 < d) (cs : List k) : value (1 : E cs d) = 1 := by
  change value (constant cs d 1) = _
  rw [value_constant hd,map_one]

variable [hm : Fact (poly cs).Monic] [hi : Fact (Irreducible (poly cs))]
    [hd : Fact ((poly cs).natDegree = d)]

include hm hi hd in
theorem positive : 0 < d := by
  rw [← hd.out]
  exact Nat.zero_lt_of_lt (natDegree_modByMonic_lt 0 hm.out
    (fun h => hi.out.not_isUnit (h.symm ▸ isUnit_one)))

include hm hi hd in
theorem value_injective : Function.Injective (value (cs:=cs) (d:=d)) := by
  intro x y h
  apply repr_injective cs d
  by_contra hn
  have hh := positive (cs:=cs) (d:=d)
  have hlt : (repr x - repr y).natDegree < (poly cs).natDegree := by
    rw [hd.out]
    exact (natDegree_sub_le _ _).trans_lt (max_lt (repr_degree hh x) (repr_degree hh y))
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt hm.out (sub_ne_zero.mpr hn) hlt
  rw [map_sub]
  exact sub_eq_zero.mpr h

variable [DecidableEq k]

/-- Compute the bounded representative of the residue of any polynomial. -/
def reduce (cs : List k) (d : ℕ) (v : List k) : E cs d :=
  ofList cs d (Reduction.rem v cs d)

def product (x y : E cs d) : E cs d :=
  reduce cs d (BinaryTwo.Dense.mul (List.ofFn x.coeffs) (List.ofFn y.coeffs))

instance : Mul (E cs d) := ⟨product⟩

/-- The class of the indeterminate, valid also in dimension one. -/
def gen (cs : List k) (d : ℕ) : E cs d := reduce cs d [0,1]

include hm hi hd in
theorem value_reduce (v : List k) : value (reduce cs d v) = AdjoinRoot.mk (poly cs) (poly v) := by
  have hn : (poly cs).natDegree ≠ 0 := by
    rw [hd.out]
    exact (positive (cs:=cs) (d:=d)).ne'
  rw [value,reduce,repr_ofList,Reduction.rem_spec hm.out hd.out,← modByMonic_eq_mod _ hm.out,
    ← AdjoinRoot.modByMonicHom_mk hm.out]
  · exact AdjoinRoot.mk_leftInverse hm.out _
  · rw [Reduction.rem_spec hm.out hd.out,← hd.out]
    exact natDegree_mod_lt _ hn

include hm hi hd in
theorem value_mul (x y : E cs d) : value (x*y) = value x * value y := by
  change value (product x y) = _
  rw [product,value_reduce,BinaryTwo.Dense.mul_spec,map_mul]
  rfl

include hm hi hd in
theorem value_gen : value (gen cs d) = AdjoinRoot.root (poly cs) := by
  simp [gen,value_reduce,poly,AdjoinRoot.mk_X]

omit [DecidableEq k] in
include hm hi hd in
theorem value_surjective : Function.Surjective (value (cs:=cs) (d:=d)) := by
  intro y
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective y
  let r := p %ₘ poly cs
  have hr : r.natDegree < d := by
    rw [← hd.out]
    exact natDegree_modByMonic_lt _ hm.out (fun h => hi.out.not_isUnit (h.symm ▸ isUnit_one))
  let v := ofFn cs fun i : Fin d => r.coeff i.val
  have hv : repr v = r := by
    ext i
    rw [repr_coeff]
    split
    · exact coeffs_ofFn _ _ _
    · rename_i h
      exact (coeff_eq_zero_of_natDegree_lt (hr.trans_le (le_of_not_gt h))).symm
  refine ⟨v,?_⟩
  rw [value,hv]
  change AdjoinRoot.mk _ (p %ₘ poly cs) = _
  rw [← AdjoinRoot.modByMonicHom_mk hm.out]
  exact AdjoinRoot.mk_leftInverse hm.out _

include hm hi hd in
private theorem product_assoc (x y z : E cs d) : x*y*z = x*(y*z) := by
  apply value_injective
  simp only [value_mul,mul_assoc]

include hm hi hd in
private theorem value_binpow (x : E cs d) (n : ℕ) : value (npowBinRec n x) = value x ^ n := by
  let _ : Semigroup (E cs d) := { mul_assoc := product_assoc }
  induction n with
  | zero => rw [npowBinRec_zero,value_one (positive (cs:=cs)),pow_zero]
  | succ n ih => rw [npowBinRec_succ,value_mul,ih,pow_succ]

/-- The size is provided as an integer. No extension-field enumeration
occurs in this exponentiation. -/
def inverse (q : ℕ) (x : E cs d) : E cs d :=
  if x = 0 then 0 else npowBinRec (q^d-2) x

variable [Fintype k]

instance : Inv (E cs d) := ⟨inverse (Fintype.card k)⟩

include hm hi hd in
private theorem cancel_inverse (x : E cs d) (hx : x ≠ 0) : x*x⁻¹ = 1 := by
  let e := Equiv.ofBijective (value (cs:=cs) (d:=d)) ⟨value_injective,value_surjective⟩
  let _ : Fintype (AdjoinRoot (poly cs)) := Fintype.ofEquiv (E cs d) e
  have hcard : Fintype.card (AdjoinRoot (poly cs)) = Fintype.card k ^ d :=
    (Fintype.card_congr e.symm).trans (card cs d)
  have hp := positive (cs:=cs) (d:=d)
  have hq : 1 < Fintype.card k ^ d := Nat.one_lt_pow hp.ne' Fintype.one_lt_card
  have hx' : value x ≠ 0 := fun he => hx (value_injective (he.trans value_zero.symm))
  have hinv : x⁻¹ = npowBinRec (Fintype.card k ^ d - 2) x := if_neg hx
  apply value_injective
  rw [hinv,value_mul,value_binpow,← pow_succ',value_one hp,
    show Fintype.card k ^ d - 2 + 1 = Fintype.card k ^ d - 1 by omega,← hcard]
  exact FiniteField.pow_card_sub_one_eq_one _ hx'

/-- The implementation of every field operation is independent of
the abstract quotient model. -/
instance instField : Field (E cs d) := by
  have hp := positive (cs:=cs) (d:=d)
  refine Field.ofMinimalAxioms _ ?_ ?_ ?_ product_assoc ?_ ?_ cancel_inverse ?_ ?_ ?_
  · intro x y z
    apply value_injective
    simp only [value_add,add_assoc]
  · intro x
    apply value_injective
    rw [value_add,value_zero,zero_add]
  · intro x
    apply value_injective
    rw [value_add,value_neg,value_zero,neg_add_cancel]
  · intro x y
    apply value_injective
    rw [value_mul,value_mul,mul_comm]
  · intro x
    apply value_injective
    rw [value_mul,value_one hp,one_mul]
  · exact if_pos rfl
  · intro x y z
    apply value_injective
    simp only [value_mul,value_add,left_distrib]
  · refine ⟨0,1,fun h => ?_⟩
    have hh := congrArg value h
    rw [value_zero,value_one hp] at hh
    exact zero_ne_one hh

/-- A constant polynomial represents a coefficient in the extension. -/
def inclusion (cs : List k) (d : ℕ) [Fact (poly cs).Monic] [Fact (Irreducible (poly cs))]
    [Fact ((poly cs).natDegree = d)] : k →+* E cs d where
  toFun := constant cs d
  map_one' := rfl
  map_zero' := by
    apply value_injective
    rw [value_constant (positive (cs:=cs)),map_zero,value_zero]
  map_add' := by
    intro a b
    apply value_injective
    simp only [value_add,value_constant (positive (cs:=cs)),map_add]
  map_mul' := by
    intro a b
    apply value_injective
    simp only [value_mul,value_constant (positive (cs:=cs)),map_mul]

instance instAlgebra : Algebra k (E cs d) := (inclusion cs d).toAlgebra

instance instCharP (p : ℕ) [CharP k p] : CharP (E cs d) p :=
  charP_of_injective_ringHom (inclusion cs d).injective p

@[simp] theorem algebraMap_apply (a : k) :
    algebraMap k (E cs d) a = constant cs d a := rfl

/-- The computational field identifies with the quotient as a k-algebra. -/
noncomputable def realization (cs : List k) (d : ℕ)
    [Fact (poly cs).Monic] [Fact (Irreducible (poly cs))]
    [Fact ((poly cs).natDegree = d)] : E cs d →ₐ[k] AdjoinRoot (poly cs) where
  toFun := value
  map_zero' := value_zero
  map_one' := value_one (positive (cs:=cs)) cs
  map_add' := value_add
  map_mul' := value_mul
  commutes' := value_constant (positive (cs:=cs)) cs

noncomputable def equivalence (cs : List k) (d : ℕ)
    [Fact (poly cs).Monic] [Fact (Irreducible (poly cs))]
    [Fact ((poly cs).natDegree = d)] : E cs d ≃ₐ[k] AdjoinRoot (poly cs) :=
  AlgEquiv.ofBijective (realization cs d) ⟨value_injective,value_surjective⟩

theorem value_aeval (p : k[X]) :
    value (aeval (gen cs d) p) = AdjoinRoot.mk (poly cs) p := by
  have h := congrArg (fun f : k[X] →ₐ[k] AdjoinRoot (poly cs) => f p)
    (aeval_algHom (realization cs d) (gen cs d))
  change aeval (value (gen cs d)) p = value (aeval (gen cs d) p) at h
  rw [← h,value_gen,AdjoinRoot.aeval_eq]

theorem aeval_coeffs (x : E cs d) : aeval (gen cs d) (poly (List.ofFn x.coeffs)) = x := by
  apply value_injective
  rw [value_aeval]
  rfl

theorem aeval_gen (cs : List k) (d : ℕ) [Fact (poly cs).Monic] [Fact (Irreducible (poly cs))]
    [Fact ((poly cs).natDegree = d)] : aeval (gen cs d) (poly cs) = 0 := by
  apply value_injective
  rw [value_aeval,AdjoinRoot.mk_self,value_zero]

omit hm hi hd in
/-- Applications that already know the cardinality of the coefficient
field may pass it explicitly instead of enumerating that field. -/
theorem inverse_eq_inv {q : ℕ} (hq : Fintype.card k = q) (x : E cs d) :
    inverse q x = x⁻¹ := by
  rw [← hq]
  rfl

theorem aeval_list (v : List k) :
    aeval (gen cs d) (poly v) = reduce cs d v := by
  apply value_injective
  rw [value_aeval,value_reduce]

end BinaryCircle.VectorField

/- BinaryCircle.RabinModulus -/

/-!
# Certified coefficient lists for finite extensions

A modulus supplies exactly the instances needed by VectorField. The
field operations read the coefficient list. All correctness properties
are proof fields and are erased.
-/

namespace BinaryCircle.Rabin

open BinaryTwo.Synthetic Polynomial

structure Modulus (K : Type*) [Field K] (d : ℕ) where
  cs : List K
  monic : (poly cs).Monic
  irreducible : Irreducible (poly cs)
  degree : (poly cs).natDegree = d
  length : cs.length = d+1

namespace Modulus

variable {K : Type*} [Field K] {d : ℕ} (M : Modulus K d)

instance : Fact (poly M.cs).Monic := ⟨M.monic⟩
instance : Fact (Irreducible (poly M.cs)) := ⟨M.irreducible⟩
instance : Fact ((poly M.cs).natDegree=d) := ⟨M.degree⟩

abbrev Extension := VectorField.E M.cs d

theorem card [Fintype K] : Fintype.card M.Extension = Fintype.card K ^ d :=
  VectorField.card M.cs d

include M in
theorem pos : 0 < d := M.irreducible.natDegree_pos.trans_eq M.degree

variable [DecidableEq K] [Fintype K]

def gen : M.Extension := VectorField.gen M.cs d

theorem root : aeval M.gen (poly M.cs) = 0 := VectorField.aeval_gen M.cs d

theorem power_basis (x : M.Extension) :
    aeval M.gen (poly (List.ofFn x.coeffs)) = x := VectorField.aeval_coeffs x

end Modulus

end BinaryCircle.Rabin

end ECSolve.TraceCRT
