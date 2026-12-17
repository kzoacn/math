import ECSolve.TraceReadDensePT
import ECSolve.TraceReadProgram
import ECSolve.NormalizePack

/-!
# Uniform bit programs for arithmetic at the unknown point

A cell stores exactly its two bounded lists. The proof of the length
bounds and the operation charge do not form part of its encoding, and
neither takes part in the computation of a value or a branch decision.
Powers are computed by a loop over the binary length of the exponent.
-/

namespace ECSolve.TraceRead

open TraceCRT.BinaryPT

section Packing

variable {K : Type} [Field K] [Pack K] {S : Surface K}

scoped instance : Pack (Cell S) := ⟨fun p => encode (p.a,p.b)⟩
scoped instance : Pack (Ratio S) := ⟨fun r => encode (r.num,r.den)⟩
scoped instance : Pack (XY S) := ⟨fun A => encode (A.x,A.y)⟩

theorem encode_charge (p : Cell S) (c : ℕ) : encode (p.charge c) = encode p := rfl

end Packing

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]

structure Ready (X : I → Tree) (S : ∀ i, Surface (K i)) : Prop where
  field : PField X K
  curve : P X (fun i => (S i).W)
  modulus : P X (fun i => (S i).g)

namespace Ready

variable {S : ∀ i, Surface (K i)} (R : Ready X S)

include R in
theorem pull {J : Type} {Y : J → Tree} {σ : J → I} (h : TraceCRT.BinaryPT.Sub X Y σ) :
    Ready Y (fun j => S (σ j)) :=
  ⟨R.field.pull h, R.curve.pull h, R.modulus.pull h⟩

include R in
theorem boundedCell : Bounded X (fun i => Cell (S i)) := by
  have hb := R.field.bounded.list (R.modulus.length_small.add (Small.const X 2))
  obtain ⟨k,hk⟩ := hb.prod hb
  exact ⟨k, fun i p => hk i (⟨p.a,p.ha⟩, ⟨p.b,p.hb⟩)⟩

include R in
theorem boundedRatio : Bounded X (fun i => Ratio (S i)) := by
  obtain ⟨k,hk⟩ := R.boundedCell.prod R.boundedCell
  exact ⟨k, fun i r => hk i (r.num,r.den)⟩

include R in
theorem boundedXY : Bounded X (fun i => XY (S i)) := by
  obtain ⟨k,hk⟩ := R.boundedRatio.prod R.boundedRatio
  exact ⟨k, fun i A => hk i (A.x,A.y)⟩

variable {p q : ∀ i, Cell (S i)} {a : ∀ i, K i} {n : I → ℕ}

theorem low (hp : P X p) : P X (fun i => (p i).a) := hp.raw.left
theorem high (hp : P X p) : P X (fun i => (p i).b) := hp.raw.right

theorem cellLoad (hp : P X p) : P X (fun i => (p i).load) := hp

theorem cellConst (S : ∀ i, Surface (K i)) (ha : P X a) :
    P X (fun i => (Cell.const (a i) : Cell (S i))) :=
  ha.singleton.pair (P.nil (A := K))

include R

theorem cellOne : P X (fun i => (1 : Cell (S i))) := cellConst _ R.field.one

theorem cellX : P X (fun i => (Cell.varX : Cell (S i))) :=
  (R.field.zero.cons R.field.one.singleton).pair (P.nil (A := K))

theorem cellY : P X (fun i => (Cell.varY : Cell (S i))) :=
  (P.nil (A := K)).pair R.field.one.singleton

theorem cellAdd (hp : P X p) (hq : P X q) : P X (fun i => p i + q i) :=
  (R.field.traceAdd (low hp) (low hq)).pair (R.field.traceAdd (high hp) (high hq))

theorem cellSub (hp : P X p) (hq : P X q) : P X (fun i => p i - q i) :=
  (R.field.traceSub (low hp) (low hq)).pair (R.field.traceSub (high hp) (high hq))

variable [∀ i, DecidableEq (K i)]

theorem cellMul (hp : P X p) (hq : P X q) : P X (fun i => p i * q i) := by
  have hk := R.field
  have hw := Normalize.Bits.coefficients R.curve
  have hac := hk.traceMul (low hp) (low hq)
  have hbd := hk.traceMul (high hp) (high hq)
  have had := hk.traceMul (low hp) (high hq)
  have hbc := hk.traceMul (high hp) (low hq)
  have hr := hk.traceMul hbd (hw.snd.snd.snd.snd.cons
    (hw.snd.snd.snd.fst.cons (hw.snd.fst.cons hk.one.singleton)))
  have hs := hk.traceMul hbd (hw.snd.snd.fst.cons hw.fst.singleton)
  have hu := hk.traceAdd hac hr
  have hv := hk.traceSub (hk.traceAdd had hbc) hs
  exact (hk.traceRem hu R.modulus).pair (hk.traceRem hv R.modulus)

theorem denseVanishes {f : ∀ i, List (K i)} (hf : P X f) :
    P X (fun i => (Dense.vanishes (S i).g (f i)).val) := by
  have hg := R.modulus
  obtain ⟨k,hk⟩ := R.field.bounded.list hg.length_small
  have ht : P X (fun i => (Dense.powRem (S i).g (f i) (S i).g.length).val) := by
    apply hg.length.loop hg.length_small (A := fun i _ => List (K i))
      (fun i j => (Dense.powRem (S i).g (f i) j).val)
    · exact ⟨k,fun i j _ => hk i ⟨_,Dense.length_powRem _ _ _ (S i).hg⟩⟩
    · exact R.field.traceRem R.field.one.singleton hg
    intro J Y σ h j _ _ hu
    have hF := R.field.pull h
    exact hF.traceRem (hF.traceMul hu (hf.pull h)) (hg.pull h)
  exact (R.field.traceLead ht).isNone

theorem cellTest (hp : P X p) : P X (fun i => (p i).test.val) :=
  (R.denseVanishes (low hp)).band (R.denseVanishes (high hp))

theorem cellPower (hp : P X p) (hn : P X n) : P X (fun i => (p i).power (n i)) := by
  let st := fun i j => (p i).powers j (n i >>> ((n i).size - j))
  obtain ⟨k,hk⟩ := R.boundedCell
  refine (hn.size.loop (A := fun i _ => Cell (S i)) hn.bitSize st
    ⟨k,fun i _ _ => hk i _⟩ R.cellOne ?_).of_encode ?_
  · intro J Y σ h j hj hjp hu
    have rt := R.pull h
    have e := (hn.pull h).shiftRight ((hn.size.pull h).nsub hjp.succ)
    have he := (e.nmod (P.const Y 2)).eq (P.const Y 0)
    have hs := rt.cellMul (cellLoad hu) (cellLoad hu)
    have hm := rt.cellMul hs (cellLoad (hp.pull h))
    apply (he.ite hs hm).of_encode
    intro t
    have hsub : (n (σ t)).size - j t = (n (σ t)).size - (j t + 1) + 1 := by
      have := hj t
      omega
    unfold st
    rw [Cell.powers,encode_charge,hsub,Nat.shiftRight_succ]
  intro i
  simp only [st, Nat.sub_self, Nat.shiftRight_zero, Cell.power, encode_charge]

end Ready
end ECSolve.TraceRead
