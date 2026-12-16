/-
Adapted from Kaiyi Zhang’s binary-dlog project, kzoacn/math commit
c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.
BinaryPT.VectorPack, BinaryPT.Dense, BinaryPT.Vector.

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

import ECSolve.PrimaryField
import ECSolve.PrimaryVectorCost

namespace ECSolve.TraceCRT

/- BinaryPT.VectorPack -/

/-!
# Coefficient encodings for polynomial-basis extensions

The code of a vector is the list of all its coordinates in increasing
order, including trailing zeros. The modulus is a parameter of the type.
No polynomial data or field tables are added to the code.
-/

namespace BinaryPT

open BinaryCircle.VectorField

section

variable {k : Type} [Pack k] {cs : List k} {d : ℕ}

instance : Pack (E cs d) := ⟨fun x => encode (List.ofFn x.coeffs)⟩

@[simp] theorem encode_vector (x : E cs d) :
    encode x = encode (List.ofFn x.coeffs) := rfl

instance [FaithfulPack k] : FaithfulPack (E cs d) where
  inj := by
    intro x y h
    have he : List.ofFn x.coeffs = List.ofFn y.coeffs := encode_injective h
    exact E.ext (congrFun (List.ofFn_injective he))

end

variable {I : Type} {X : I → Tree} {k : I → Type} [∀ i, Pack (k i)]
  {d : I → ℕ} {cs : ∀ i, List (k i)} {x : ∀ i, E (cs i) (d i)}

theorem Bounded.vector (hk : Bounded X k) (hs : Small X d) :
    Bounded X (fun i => E (cs i) (d i)) := by
  obtain ⟨a, ha⟩ := hk.list hs
  exact ⟨a, fun i v => ha i ⟨List.ofFn v.coeffs, by simp⟩⟩

theorem P.vectorCoeffs (hx : P X x) :
    P X (fun i => List.ofFn (x i).coeffs) := hx

theorem P.of_vectorCoeffs (hx : P X (fun i => List.ofFn (x i).coeffs)) :
    P X x := hx

theorem P.vectorCoeff {j : ∀ i, Fin (d i)} (hx : P X x) (hj : P X j) :
    P X (fun i => (x i).coeffs (j i)) := by
  have hlt : ∀ i, (j i).val < (List.ofFn (x i).coeffs).length := fun i => by
    rw [List.length_ofFn]
    exact (j i).isLt
  exact (hx.vectorCoeffs.getElem hj.finVal hlt).congr fun i => by simp

theorem P.vectorCoeffFn (hx : P X x) : PF X (fun i => (x i).coeffs) :=
  fun {_ _ _} h {_} hj => (hx.pull h).vectorCoeff hj

end BinaryPT

/- BinaryPT.Dense -/

/-!
# Uniform arithmetic on ascending coefficient lists

Addition queries the two lists with zero as the default coefficient.
Convolution and leading-term search run on suffixes. Division and Euclid
keep their states fixed after the first successful stopping test.
-/

namespace BinaryPT.PField

open BinaryTwo BinaryTwo.Synthetic BinaryCircle

section Lists

variable {k : Type} [Field k]

private theorem tabulate_add (a b : List k) :
    (List.range (max a.length b.length)).map (fun j => a.getD j 0 + b.getD j 0) =
      Dense.add a b := by
  apply List.ext_getElem (by rw [List.length_map, List.length_range, Dense.add_length])
  intro j _ hj
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, ← coeff_poly, ← coeff_poly, ← Polynomial.coeff_add,
    ← Dense.add_spec, coeff_poly, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem fold_mul (a b : List k) :
    a.foldr (fun c l => Dense.add (Dense.scale c b) (0 :: l)) [] = Dense.mul a b := by
  induction a with
  | nil => rfl
  | cons c a ih => rw [List.foldr_cons, ih, Dense.mul]

variable [DecidableEq k]

private theorem fold_top (a : List k) :
    a.foldr (fun c (u : ℕ × k) => if u.2 = 0 then (0,c) else (u.1 + 1,u.2)) (0,0) =
      Dense.top a := by
  induction a with
  | nil => rfl
  | cons c a ih => rw [List.foldr_cons, ih, Dense.top]

end Lists

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {a b : ∀ i, List (K i)} {x : ∀ i, K i} {n : I → ℕ}

theorem denseAdd (hK : PField X K) (ha : P X a) (hb : P X b) :
    P X (fun i => Dense.add (a i) (b i)) := by
  refine ((ha.length.nmax hb.length).tabulate (ha.length_small.max hb.length_small)
    (g := fun i j => (a i).getD j 0 + (b i).getD j 0) ?_).congr fun i => tabulate_add _ _
  intro J Y σ h j _ hj
  have hF := hK.pull h
  exact hF.add ((ha.pull h).listGetD hj hF.zero) ((hb.pull h).listGetD hj hF.zero)

theorem denseScale (hK : PField X K) (hx : P X x) (ha : P X a) :
    P X (fun i => Dense.scale (x i) (a i)) := by
  unfold Dense.scale
  apply ha.map
  intro J Y σ h y _ hy
  exact (hK.pull h).mul (hx.pull h) hy

theorem denseMon (hK : PField X K) (hn : P X n) (hs : Small X n) (hx : P X x) :
    P X (fun i => Dense.mon (n i) (x i)) :=
  (hn.replicate hs hK.zero).append hx.singleton

theorem denseMul (hK : PField X K) (ha : P X a) (hb : P X b) :
    P X (fun i => Dense.mul (a i) (b i)) := by
  refine (ha.foldr (f := fun i c l => Dense.add (Dense.scale c (b i)) (0 :: l))
    (P.nil (A := K)) ?_ ?_).congr fun i => fold_mul _ _
  · intro J Y σ h c l hc hl
    have hF := hK.pull h
    exact hF.denseAdd (hF.denseScale hc (hb.pull h)) (hF.zero.cons hl)
  · obtain ⟨k, hk⟩ := hK.bounded.list (ha.length_small.add hb.length_small)
    refine ⟨k, fun i j _ => ?_⟩
    rw [fold_mul]
    refine hk i ⟨_, (Dense.mul_length _ _).trans ?_⟩
    rw [List.length_drop]
    exact Nat.add_le_add_right (Nat.sub_le _ _) _

variable [∀ i, DecidableEq (K i)]

theorem smallDenseTop (_hK : PField X K) (ha : P X a) :
    Small X (fun i => (Dense.top (a i)).1) :=
  ha.length_small.mono fun i => Nat.le_of_succ_le_succ (DenseCost.fuel (a i) le_rfl)

theorem denseTop (hK : PField X K) (ha : P X a) :
    P X (fun i => Dense.top (a i)) := by
  refine (ha.foldr (f := fun i c (u : ℕ × K i) =>
      if u.2 = 0 then (0,c) else (u.1 + 1,u.2))
    ((P.const X (0 : ℕ)).pair hK.zero) ?_ ?_).congr fun i => fold_top _
  · intro J Y σ h c u hc hu
    exact ((hK.pull h).isZero hu.snd).ite ((P.const Y (0 : ℕ)).pair hc)
      (hu.fst.succ.pair hu.snd)
  · obtain ⟨k, hk⟩ := (Bounded.fin ha.length.succ).prod hK.bounded
    refine ⟨k, fun i j _ => ?_⟩
    rw [fold_top]
    have hd := DenseCost.fuel ((a i).drop j)
      (show ((a i).drop j).length ≤ (a i).length by rw [List.length_drop]; exact Nat.sub_le _ _)
    exact hk i (⟨_, hd⟩, (Dense.top ((a i).drop j)).2)

theorem denseTrim (hK : PField X K) (ha : P X a) :
    P X (fun i => Dense.trim (a i)) :=
  ha.take (hK.denseTop ha).fst.succ

theorem denseStep (hK : PField X K) (ha : P X a) (hb : P X b) :
    P X (fun i => Dense.step (a i) (b i)) := by
  have hu := hK.denseTop ha
  have hv := hK.denseTop hb
  have hz := (hu.fst.nsub hv.fst).replicate
    ((hK.smallDenseTop ha).sub (fun i => (Dense.top (b i)).1)) hK.zero
  exact hK.denseAdd ha (hz.append
    (hK.denseScale (hK.neg (hK.div hu.snd hv.snd)) (hK.denseTrim hb)))

section Division

variable {k : Type} [Field k] [DecidableEq k]

private def divideOnce (a b : List k) : List k :=
  if (Dense.top a).2 = 0 ∨ (Dense.top b).2 = 0 ∨ (Dense.top a).1 < (Dense.top b).1
  then a else Dense.step a b

private theorem divideOnce_remAux (n : ℕ) (a b : List k) :
    divideOnce (Dense.remAux n a b) b = Dense.remAux (n + 1) a b := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Dense.remAux, Dense.remAux]
    (try dsimp only); split
    · rename_i h
      exact if_pos h
    · exact ih _

private theorem denseDivideOnce (hK : PField X K) (ha : P X a) (hb : P X b) :
    P X (fun i => divideOnce (a i) (b i)) := by
  have hu := hK.denseTop ha
  have hv := hK.denseTop hb
  have ht := (hK.isZero hu.snd).bor ((hK.isZero hv.snd).bor (hu.fst.nlt hv.fst))
  exact (ht.bite ha (hK.denseStep ha hb)).congr fun i => by simp [divideOnce]

/-- A pass with zero dividend or divisor leaves the state unchanged.
The bound also covers fuel larger than the initial degree. -/
theorem denseRemAux (hK : PField X K) (hn : P X n) (hs : Small X n)
    (ha : P X a) (hb : P X b) :
    P X (fun i => Dense.remAux (n i) (a i) (b i)) := by
  refine hn.loop hs (fun i j => Dense.remAux j (a i) (b i)) ?_ ha ?_
  · obtain ⟨d, hd⟩ := hK.bounded.list (ha.length_small.max hb.length_small)
    refine ⟨d, fun i j _ => ?_⟩
    have bound := DenseCost.division_loop_bound j (a i) (b i)
      (le_max_left _ _) (le_max_right _ _)
    exact hd i ⟨_, bound.1⟩
  · intro J Y σ h j _ _ hu
    exact ((hK.pull h).denseDivideOnce hu (hb.pull h)).congr fun _ => divideOnce_remAux _ _ _

theorem denseRem (hK : PField X K) (ha : P X a) (hb : P X b) :
    P X (fun i => Dense.rem (a i) (b i)) :=
  hK.denseTrim (hK.denseRemAux (hK.denseTop ha).fst.succ (hK.smallDenseTop ha).succ ha hb)

end Division

section Euclid

variable {k : Type} [Field k] [DecidableEq k]

private def euclid (u : List k × List k) : List k × List k :=
  if (Dense.top u.1).2 = 0 then u else (Dense.rem u.2 u.1, u.1)

private theorem euclid_gcdAux (n : ℕ) (a b : List k) :
    (euclid^[n] (a,b)).2 = Dense.gcdAux n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Dense.gcdAux]
    split
    · rename_i h
      have he : euclid (a,b) = (a,b) := if_pos h
      rw [he, Function.iterate_fixed he]
    · rename_i h
      rw [show euclid (a,b) = (Dense.rem b a, a) from if_neg h]
      exact ih _ _

private theorem euclid_lengths (n : ℕ) (a b : List k) {L : ℕ}
    (ha : a.length ≤ L) (hb : b.length ≤ L) :
    (euclid^[n] (a,b)).1.length ≤ L ∧ (euclid^[n] (a,b)).2.length ≤ L := by
  induction n with
  | zero => exact ⟨ha, hb⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    unfold euclid at *
    split
    · exact ih
    · exact ⟨(DenseCost.division_bound _ _ ih.2 ih.1).1, ih.1⟩

/-- Both remainders have length bounded by the longer input throughout
the run, including passes following an early stop. -/
theorem denseGcdAux (hK : PField X K) (hn : P X n) (hs : Small X n)
    (ha : P X a) (hb : P X b) :
    P X (fun i => Dense.gcdAux (n i) (a i) (b i)) := by
  refine (hn.loop hs (fun i j => euclid^[j] (a i,b i)) ?_ (ha.pair hb) ?_).snd.congr
    fun _ => euclid_gcdAux _ _ _
  · have hl := hK.bounded.list (ha.length_small.max hb.length_small)
    obtain ⟨d, hd⟩ := hl.prod hl
    refine ⟨d, fun i j _ => ?_⟩
    have h := euclid_lengths j (a i) (b i) (le_max_left _ _) (le_max_right _ _)
    exact hd i (⟨_, h.1⟩, ⟨_, h.2⟩)
  · intro J Y σ h j _ _ hu
    have hF := hK.pull h
    have ht := hF.isZero (hF.denseTop hu.fst).snd
    exact (ht.ite hu ((hF.denseRem hu.snd hu.fst).pair hu.fst)).congr
      fun _ => (Function.iterate_succ_apply' euclid _ _).symm

theorem denseGcd (hK : PField X K) (ha : P X a) (hb : P X b) :
    P X (fun i => Dense.gcd (a i) (b i)) :=
  hK.denseTrim (hK.denseGcdAux (hK.denseTop ha).fst.succ (hK.smallDenseTop ha).succ ha hb)

end Euclid

end BinaryPT.PField

/- BinaryPT.Vector -/

/-!
# Uniform arithmetic in polynomial-basis extensions

Each operation computes the fixed-length coefficient list of its result.
The degree bounds the number of coefficients. Inversion uses only the
binary digits of the exponent, even when the extension has large order.
-/

namespace BinaryPT

open BinaryCircle BinaryCircle.VectorField

variable {I : Type} {X : I → Tree} {k : I → Type} [∀ i, Pack (k i)]
  {d : I → ℕ} {cs : ∀ i, List (k i)}

theorem P.vectorOfFn {f : ∀ i, Fin (d i) → k i}
    (hd : P X d) (hs : Small X d) (hf : PF X f) :
    P X (fun i => VectorField.ofFn (cs i) (f i)) := by
  apply P.of_vectorCoeffs
  apply (hd.ofFn hs hf).congr
  intro i
  exact congrArg List.ofFn (funext fun j => (coeffs_ofFn _ _ j).symm)

namespace PField

variable [∀ i, Field (k i)] {x y : ∀ i, E (cs i) (d i)}

theorem vectorOfList (hk : PField X k) (hd : P X d) (hs : Small X d)
    {v : ∀ i, List (k i)} (hv : P X v) :
    P X (fun i => VectorField.ofList (cs i) (d i) (v i)) := by
  unfold VectorField.ofList
  apply hd.vectorOfFn hs
  intro J Y σ h j hj
  exact ((hv.pull h).listGetD hj.finVal (hk.zero.pull h)).congr fun t => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_toArray]

theorem vectorConstant (hk : PField X k) (hd : P X d) (hs : Small X d)
    {a : ∀ i, k i} (ha : P X a) :
    P X (fun i => constant (cs i) (d i) (a i)) := by
  unfold constant
  apply hd.vectorOfFn hs
  intro J Y σ h j hj
  exact (hj.finVal.eq (P.const Y 0)).ite (ha.pull h) (hk.zero.pull h)

private theorem vectorZero (hk : PField X k) (hd : P X d) (hs : Small X d) :
    P X (fun i => (0 : E (cs i) (d i))) :=
  hd.vectorOfFn hs (f := fun i _ => (0 : k i)) fun {_ _ _} h {_} _ => hk.zero.pull h

private theorem vectorAdd (hk : PField X k) (hd : P X d) (hs : Small X d)
    (hx : P X x) (hy : P X y) : P X (fun i => x i + y i) :=
  hd.vectorOfFn hs (f := fun i j => (x i).coeffs j + (y i).coeffs j)
    fun {_ _ _} h {_} hj => hk.addFn h (hx.vectorCoeffFn h hj) (hy.vectorCoeffFn h hj)

private theorem vectorNeg (hk : PField X k) (hd : P X d) (hs : Small X d)
    (hx : P X x) : P X (fun i => -x i) :=
  hd.vectorOfFn hs (f := fun i j => -(x i).coeffs j)
    fun {_ _ _} h {_} hj => hk.negFn h (hx.vectorCoeffFn h hj)

private theorem pow_eq_binary {A : Type} [Monoid A] (x : A) (n : ℕ) :
    x ^ n = npowBinRec n x := by
  induction n with
  | zero => rw [pow_zero, npowBinRec_zero]
  | succ n ih => rw [pow_succ, npowBinRec_succ, ih]

variable [∀ i, DecidableEq (k i)]

/-- For monic divisors the division-free reduction agrees coefficient
by coefficient with ordinary dense polynomial division. -/
theorem extensionReduce (hk : PField X k) (M : ∀ i, Rabin.Modulus (k i) (d i))
    (hM : P X (fun i => (M i).cs)) (hd : P X d) (hs : Small X d)
    {v : ∀ i, List (k i)} (hv : P X v) :
    P X (fun i => VectorField.reduce (M i).cs (d i) (v i)) := by
  apply hk.vectorOfList hd hs
  apply (hk.denseRem hv hM).congr
  intro i
  rw [Reduction.rem, Reduction.aux_eq (M i).monic (M i).degree]
  rfl

/-- Reducing the indeterminate works also in degree one. -/
theorem extensionGen (hk : PField X k) (M : ∀ i, Rabin.Modulus (k i) (d i))
    (hM : P X (fun i => (M i).cs)) (hd : P X d) (hs : Small X d) :
    P X (fun i => (M i).gen) :=
  hk.extensionReduce M hM hd hs (hk.zero.cons hk.one.singleton)

private theorem extensionMul (hk : PField X k) (M : ∀ i, Rabin.Modulus (k i) (d i))
    (hM : P X (fun i => (M i).cs)) (hd : P X d) (hs : Small X d) :
    PF₂ X (fun i (x y : (M i).Extension) => x * y) := by
  intro J Y σ h x y hx hy
  exact (hk.pull h).extensionReduce (fun j => M (σ j)) (hM.pull h) (hd.pull h) (hs.pull h)
    ((hk.pull h).denseMul hx.vectorCoeffs hy.vectorCoeffs)

variable [∀ i, Fintype (k i)]

/-- Apply the constant embedding by writing the zeroth coefficient and
padding the remaining entries with zero. -/
theorem extensionMap (hk : PField X k) (M : ∀ i, Rabin.Modulus (k i) (d i))
    (hd : P X d) (hs : Small X d) :
    PF X (fun i => ⇑(algebraMap (k i) (M i).Extension)) := by
  intro J Y σ h a ha
  exact (hk.pull h).vectorConstant (cs := fun j => (M (σ j)).cs) (hd.pull h) (hs.pull h) ha

/-- A uniform arithmetic program for the entire family of certified
extensions. Only the order of the coefficient field is used for inversion. -/
theorem extension (hk : PField X k) (M : ∀ i, Rabin.Modulus (k i) (d i))
    (hM : P X (fun i => (M i).cs)) (hd : P X d) (hs : Small X d)
    (hq : P X (fun i => Fintype.card (k i))) :
    PField X (fun i => (M i).Extension) := by
  have hb : Bounded X (fun i => (M i).Extension) := hk.bounded.vector hs
  have hf : ∀ i, FaithfulPack (M i).Extension := by
    have := hk.faithful
    intro i
    infer_instance
  have hz : P X (fun i => (0 : (M i).Extension)) := hk.vectorZero hd hs
  have ho : P X (fun i => (1 : (M i).Extension)) := hk.vectorConstant hd hs hk.one
  have hmul : PF₂ X (fun i (x y : (M i).Extension) => x * y) := hk.extensionMul M hM hd hs
  refine ⟨hb, hf, hz, ho, ?_, hmul, ?_, ?_⟩
  · intro J Y σ h x y hx hy
    exact (hk.pull h).vectorAdd (hd.pull h) (hs.pull h) hx hy
  · intro J Y σ h x hx
    exact (hk.pull h).vectorNeg (hd.pull h) (hs.pull h) hx
  · intro J Y σ h x hx
    have hn := ((hq.npow hd hs).nsub (P.const X 2)).pull h
    have hp := P.monoidPow (ho.pull h) (hmul.pull h) (hb.pull h) hx hn
    apply ((hx.eq (hz.pull h)).ite (hz.pull h) hp).congr
    intro j
    rw [pow_eq_binary]
    rfl

/-- The modulus list itself supplies both the degree and its numerical
bound, without a separate input for the degree. -/
theorem extensionOfCoeffs (hk : PField X k) (M : ∀ i, Rabin.Modulus (k i) (d i))
    (hM : P X (fun i => (M i).cs)) (hq : P X (fun i => Fintype.card (k i))) :
    PField X (fun i => (M i).Extension) := by
  have he (i : I) : (M i).cs.length.pred = d i := by rw [(M i).length, Nat.pred_succ]
  exact hk.extension M hM (hM.length.pred.congr he) (hM.length_small.pred.congr he) hq

end PField
end BinaryPT

end ECSolve.TraceCRT
