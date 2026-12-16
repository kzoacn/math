import ECSolve.GaussInput
import ECSolve.GaussHeights

/-!
# Computing the integer precision and bit-length polynomials

The same bounds are used at every iteration of the matrix loop and in
every search. Each exponent has polynomial numerical value relative to
the input tree of the binary program.
-/

namespace ECSolve.Gauss.Program
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open BinaryEC BinaryEC.ThetaBox

structure Short {I : Type} (X : I → Tree) (a : I → ℕ) : Prop where
  prog : P X a
  bound : Small X a

variable {I L : Type} {X : I → Tree} {Y : L → Tree} {σ : L → I}
  {a b r q w : I → ℕ} {J : ∀ i, Job (a i)}

namespace Short

theorem pull (h : Short X a) (e : BinaryPT.Sub X Y σ) :
    Short Y (fun i => a (σ i)) := ⟨h.prog.pull e,h.bound.pull e⟩

theorem const (X : I → Tree) (k : ℕ) : Short X (fun _ => k) :=
  ⟨P.const X k,Small.const X k⟩

theorem add (h : Short X a) (k : Short X b) : Short X (fun i => a i + b i) :=
  ⟨h.prog.nadd k.prog,h.bound.add k.bound⟩

theorem mul (h : Short X a) (k : Short X b) : Short X (fun i => a i * b i) :=
  ⟨h.prog.nmul k.prog,h.bound.mul k.bound⟩

theorem succ (h : Short X a) : Short X (fun i => a i + 1) := ⟨h.prog.succ,h.bound.succ⟩

theorem pow (h : Short X a) (k : ℕ) : Short X (fun i => a i ^ k) :=
  ⟨h.prog.npow_const k,h.bound.pow k⟩

theorem envelope (hr : Short X r) (ha : Short X a) (hb : Short X b) :
    Short X (fun i => envelopeBits (r i) (a i) (b i)) := by
  have ht := ha.mul (const X 3)
  have frame := hr.add (ht.add ((hr.add ht).mul hr))
  have center := ((const X 0).add frame).succ
  have step := (center.add ((center.mul (const X 2)).add ht)).succ
  have ready := hb.add step
  have inv := ha.add ((hr.mul hr).add (ready.mul hr))
  have change := (center.add inv).succ
  have changed := (hr.add ((hr.add change).add ready)).add change
  exact ready.add (inv.add (change.add
    (((hr.mul hr).add (change.mul hr)).add ((const X 0).add changed).succ)))

theorem scale (hr : Short X r) (hp : Short X a) :
    Short X (fun i => scaleBits (r i) (a i)) :=
  (hp.mul (const X 2)).add ((hp.mul (const X 2)).mul hr)

theorem operand (hr : Short X r) (hp : Short X a) (hi : Short X b) :
    Short X (fun i => operandBits (r i) (a i) (b i)) :=
  hr.envelope (hr.scale hp) (hi.add (hr.scale hp)).succ

theorem update (hr : Short X r) (hq : Short X q) (hw : Short X w) :
    Short X (fun i => updateBits (r i) (q i) (w i)) :=
  hq.add ((((const X 0).add (hr.add hq)).succ).mul
    (((const X 2).mul hw).add (const X 2)))

theorem columns (hr : Short X r) (hp : Short X a) (hi : Short X b) :
    Short X (fun i => columnBits (r i) (a i) (b i)) :=
  (hr.update (hr.operand hp hi) ((const X 4).mul hp)).add (hr.scale hp)

theorem period (hr : Short X r) (hp : Short X a) (hi : Short X b) :
    Short X (fun i => periodBits (r i) (a i) (b i)) :=
  (((hr.mul hr).add ((hr.columns hp hi).mul hr)).mul (const X 2)).add (hr.operand hp hi)

theorem start (hr : Short X r) (hp : Short X a) (hi : Short X b) :
    Short X (fun i => startBits (r i) (a i) (b i)) := by
  have width := ((const X 1).add
    (hp.add ((((const X 7).add hr).add (const X 0)).succ.succ.succ))).succ
  have center := ((((hi.add (const X 0)).succ.add hp).succ).add (hp.add width)).succ
  exact (((const X 0).add center).succ.add (hi.add ((hr.add hi).add center)).succ).succ

theorem gain (hr : Short X r) (hq : Short X q) :
    Short X (fun i => gainBits (r i) (q i)) :=
  ((((const X 1).add hq).succ.add (hr.add hq)).succ.add (hr.add (hr.add hq))).succ

theorem state (hr : Short X r) (hp : Short X a) (hi : Short X b) :
    Short X (fun i => stateBits (r i) (a i) (b i)) :=
  (hr.start hp hi).add ((hr.gain (hr.operand hp hi)).mul
    (((const X 12).mul hp).add (const X 2)))

theorem search (hr : Short X r) (hp : Short X a) (hi : Short X b) :
    Short X (fun i => searchBits (r i) (a i) (b i)) := by
  have den := (((const X 1).add hp).add hp).add hi
  exact ((hr.period hp hi).add (den.add (hr.state hp hi))).add ((const X 13).add hp)

theorem input (hr : Short X r) (hb : Short X b) :
    Short X (fun i => Enumeration.IntData.inputHeight (r i) (b i)) :=
  (hb.mul ((hr.mul hr).add hr.succ)).add hb

theorem encoding (hr : Short X r) (hb : Short X b) :
    Short X (fun i => Enumeration.encodingHeight (r i) (b i)) :=
  ((hb.add (((hr.add hb).mul hr).mul hr.succ)).add
    (hb.add (((hr.succ.pow 2).add hb).mul hr))).add hr.succ

theorem accuracy (hr : Short X r) (hp : Short X a) (hh : Short X b) :
    Short X (fun i => Gauss.allowance (a i) (b i) (r i)) :=
  (hp.add (const X 2)).add ((hh.add (const X 2)).mul
    (((const X 1).add hr).succ.add ((const X 4).mul hp)))

end Short

namespace Prepared

theorem rank (h : Prepared X J) : Short X (fun i => Fintype.card (Ax (a i))) :=
  ⟨axis_count h.dim,axis_small h.scale.rank_small⟩

theorem prec (h : Prepared X J) : Short X (fun i => (J i).P) :=
  ⟨h.precision,h.scale.work_small⟩

theorem magnitude (h : Prepared X J) : Short X (fun i => (J i).I) := ⟨h.height,h.small⟩

theorem coeff (h : Prepared X J) : Short X (fun i => (J i).costHeight) :=
  h.prec.add (h.rank.period h.prec h.magnitude)

theorem branch (h : Prepared X J) : Short X (fun i => (J i).branchSize) :=
  h.rank.input (h.rank.search h.prec h.magnitude)

theorem accuracy (h : Prepared X J) : Short X
    (fun i => Gauss.allowance (J i).P (J i).costHeight (Fintype.card (Ax (a i)))) :=
  h.rank.accuracy h.prec h.coeff

end Prepared
end ECSolve.Gauss.Program
