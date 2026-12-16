import ECSolve.TraceReadCellPT

/-!
# Uniform programs for the symbolic point formulas

A point occupies four cell encodings of bounded width. The number of
additions in `advance` must have a polynomial value. The Frobenius
exponent needs only a polynomial bit length.
-/

namespace ECSolve.TraceRead.Ready

open TraceCRT.BinaryPT

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
  {S : ∀ i, Surface (K i)} (R : Ready X S)
  {p q : ∀ i, Cell (S i)} {a : ∀ i, K i} {n : I → ℕ}
  {r t : ∀ i, Ratio (S i)} {A B C : ∀ i, XY (S i)}

theorem num (hr : P X r) : P X (fun i => (r i).num) := hr.raw.left
theorem den (hr : P X r) : P X (fun i => (r i).den) := hr.raw.right
theorem abscissa (hA : P X A) : P X (fun i => (A i).x) := hA.raw.left
theorem ordinate (hA : P X A) : P X (fun i => (A i).y) := hA.raw.right
theorem pointLoad (hA : P X A) : P X (fun i => (A i).load) := hA

include R

theorem ratOfCell (hp : P X p) : P X (fun i => Ratio.ofCell (p i)) :=
  hp.pair R.cellOne

theorem ratCo (ha : P X a) : P X (fun i => (Ratio.co (a i) : Ratio (S i))) :=
  R.ratOfCell (cellConst S ha)

theorem pointOfCells (hp : P X p) (hq : P X q) :
    P X (fun i => XY.ofCells (p i) (q i)) :=
  (R.ratOfCell hp).pair (R.ratOfCell hq)

theorem pointStart : P X (fun i => (XY.start : XY (S i))) :=
  R.pointOfCells R.cellX R.cellY

variable [∀ i, DecidableEq (K i)]

theorem ratAdd (hr : P X r) (ht : P X t) : P X (fun i => r i + t i) :=
  (R.cellAdd (R.cellMul (num hr) (den ht)) (R.cellMul (num ht) (den hr))).pair
    (R.cellMul (den hr) (den ht))

theorem ratSub (hr : P X r) (ht : P X t) : P X (fun i => r i - t i) :=
  (R.cellSub (R.cellMul (num hr) (den ht)) (R.cellMul (num ht) (den hr))).pair
    (R.cellMul (den hr) (den ht))

theorem ratMul (hr : P X r) (ht : P X t) : P X (fun i => r i * t i) :=
  (R.cellMul (num hr) (num ht)).pair (R.cellMul (den hr) (den ht))

theorem ratDiv (hr : P X r) (ht : P X t) : P X (fun i => r i / t i) :=
  (R.cellMul (num hr) (den ht)).pair (R.cellMul (den hr) (num ht))

theorem ratSame (hr : P X r) (ht : P X t) : P X (fun i => ((r i).same (t i)).val) :=
  R.cellTest (R.cellSub (R.cellMul (num hr) (den ht)) (R.cellMul (num ht) (den hr)))

theorem pointFirst (hn : P X n) : P X (fun i => (XY.first (n i) : XY (S i))) :=
  R.pointOfCells (R.cellPower R.cellX hn) (R.cellPower R.cellY hn)

theorem pointSecond (hn : P X n) : P X (fun i => (XY.second (n i) : XY (S i))) :=
  R.pointOfCells (R.cellPower (R.cellPower R.cellX hn) hn)
    (R.cellPower (R.cellPower R.cellY hn) hn)

theorem pointSame (hA : P X A) (hB : P X B) : P X (fun i => ((A i).same (B i)).val) :=
  (R.ratSame (abscissa hA) (abscissa hB)).band (R.ratSame (ordinate hA) (ordinate hB))

theorem pointNegY (hr : P X r) (ht : P X t) : P X (fun i => XY.negY (r i) (t i)) := by
  have hw := Normalize.Bits.coefficients R.curve
  have h := R.ratSub (R.ratCo R.field.zero) ht
  exact R.ratSub (R.ratSub h (R.ratMul (R.ratCo hw.fst) hr)) (R.ratCo hw.snd.snd.fst)

theorem pointNeg (hA : P X A) : P X (fun i => (A i).neg) :=
  (abscissa hA).pair (R.pointNegY (abscissa hA) (ordinate hA))

theorem secant (hA : P X A) (hB : P X B) : P X (fun i => (A i).secant (B i)) :=
  R.ratDiv (R.ratSub (ordinate hA) (ordinate hB)) (R.ratSub (abscissa hA) (abscissa hB))

theorem tangent (hA : P X A) : P X (fun i => (A i).tangent) := by
  have hw := Normalize.Bits.coefficients R.curve
  have hx := abscissa hA
  have hy := ordinate hA
  have h₂ : P X (fun i => (2 : K i)) :=
    (R.field.natCast (P.const X 2)).congr fun _ => by norm_num
  have h₃ : P X (fun i => (3 : K i)) :=
    (R.field.natCast (P.const X 3)).congr fun _ => by norm_num
  have h₁ := R.ratMul (R.ratCo h₃) (R.ratMul hx hx)
  have h₂' := R.ratMul (R.ratMul (R.ratCo h₂) (R.ratCo hw.snd.fst)) hx
  have h₄ := R.ratAdd (R.ratAdd h₁ h₂') (R.ratCo hw.snd.snd.snd.fst)
  have h₅ := R.ratMul (R.ratCo hw.fst) hy
  exact R.ratDiv (R.ratSub h₄ h₅) (R.ratSub hy (R.pointNegY hx hy))

theorem lineX (hA : P X A) (hB : P X B) (hr : P X r) :
    P X (fun i => XY.lineX (A i) (B i) (r i)) := by
  have hw := Normalize.Bits.coefficients R.curve
  have h := R.ratAdd (R.ratMul hr hr) (R.ratMul (R.ratCo hw.fst) hr)
  exact R.ratSub (R.ratSub (R.ratSub h (R.ratCo hw.snd.fst)) (abscissa hA)) (abscissa hB)

theorem line (hA : P X A) (hB : P X B) (hr : P X r) :
    P X (fun i => XY.line (A i) (B i) (r i)) := by
  have hx := R.lineX hA hB hr
  have hy := R.ratAdd (R.ratMul hr (R.ratSub hx (abscissa hA))) (ordinate hA)
  exact hx.pair (R.pointNegY hx hy)

theorem chord (hA : P X A) (hB : P X B) :
    P X (fun i => (A i).chord (B i)) := R.line hA hB (R.secant hA hB)

theorem double (hA : P X A) : P X (fun i => (A i).double) := R.line hA hA (R.tangent hA)

theorem advance (hA : P X A) (hn : P X n) (hs : Small X n) :
    P X (fun i => ((A i).advance (n i)).val) := by
  obtain ⟨k,hk⟩ := R.boundedXY
  refine hn.loop hs (A := fun i _ => XY (S i)) (fun i j => ((A i).advance j).val)
    ⟨k,fun i _ _ => hk i _⟩ hA ?_
  intro J Y σ h j _ hj hu
  have r := R.pull h
  have ht := pointLoad (hA.pull h)
  apply ((hj.eq (P.const Y 0)).ite (r.double ht) (r.chord (pointLoad hu) ht)).congr
  intro t
  cases j t with
  | zero => rfl
  | succ j => rw [if_neg (Nat.succ_ne_zero j)]; rfl

theorem times (hA : P X A) (hn : P X n) (hs : Small X n) :
    P X (fun i => ((A i).times (n i)).val) :=
  R.advance hA (hn.nsub (P.const X 1)) (hs.sub (fun _ => 1))

theorem checksSum (hA : P X A) (hB : P X B) (hC : P X C) :
    P X (fun i => ((A i).checksSum (B i) (C i)).val) := by
  have ha := pointLoad hA
  have hb := pointLoad hB
  have hc := pointLoad hC
  have hx := R.ratSame (abscissa ha) (abscissa hb)
  have hd := (R.pointSame ha hb).band (R.pointSame (R.double ha) hc)
  have ht := R.pointSame (R.chord ha hb) hc
  apply (hx.bite hd ht).congr
  intro i
  simp only [XY.checksSum]
  split <;> rfl

theorem checksInverse (hA : P X A) (hB : P X B) :
    P X (fun i => ((A i).checksInverse (B i)).val) := by
  simp only [XY.checksInverse]
  exact R.pointSame (pointLoad hA) (R.pointNeg (pointLoad hB))

end ECSolve.TraceRead.Ready
