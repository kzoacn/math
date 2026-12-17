import ECSolve.GaussCodes
import ECSolve.IntegralAxis
import ECSolve.TraceCRTScale

/-!
# Binary programs for the signed arithmetic of the finite sums

The scalar code of a Gaussian integer is the pair of signed coordinates.
Sums of Gaussian integers use the two integer accumulators.
-/

namespace ECSolve.Gauss.Program

open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT ECSolve.Scalar
open BinaryEC.ThetaBox

instance : Pack GaussianInt := ⟨fun z => encode (z.re,z.im)⟩

instance : FaithfulPack GaussianInt where
  inj := by
    intro z w h
    have he : (z.re,z.im) = (w.re,w.im) := encode_injective h
    exact Zsqrtd.ext (Prod.mk.inj he).1 (Prod.mk.inj he).2

variable {I : Type} {X : I → Tree} {m n : I → ℕ}

theorem nsum (hn : P X n) (hs : Small X n) {f : ∀ i, Fin (n i) → ℕ}
    (hf : PF X f) : P X (fun i => ∑ j, f i j) :=
  (list_nsum (hn.ofFn hs hf)).congr fun _ => List.sum_ofFn

theorem nprod (hn : P X n) (hs : Small X n) {f : ∀ i, Fin (n i) → ℕ}
    (hf : PF X f) : P X (fun i => ∏ j, f i j) :=
  (list_nprod (hn.ofFn hs hf)).congr fun _ => List.prod_ofFn

theorem isum (hn : P X n) (hs : Small X n) {f : ∀ i, Fin (n i) → ℤ}
    (hf : PF X f) : P X (fun i => ∑ j, f i j) :=
  (list_isum (hn.ofFn hs hf)).congr fun _ => List.sum_ofFn

theorem iprod (hn : P X n) (hs : Small X n) {f : ∀ i, Fin (n i) → ℤ}
    (hf : PF X f) : P X (fun i => ∏ j, f i j) :=
  (list_iprod (hn.ofFn hs hf)).congr fun _ => List.prod_ofFn

theorem allFin (hn : P X n) (hs : Small X n) {f : ∀ i, Fin (n i) → Prop}
    [∀ i j, Decidable (f i j)] (hf : PF X (fun i j => decide (f i j))) :
    P X (fun i => decide (∀ j, f i j)) := by
  have ht := (hn.finRange hs).all (p:=fun i j => decide (f i j)) (fun {_ _ _} h {_} _ hx => hf h hx)
  apply ht.congr
  intro i
  apply Bool.eq_iff_iff.mpr
  simp

theorem nsumAx (hn : P X n) (hs : Small X n) {f : ∀ i, Ax (n i) → ℕ}
    (hf : PF X f) : P X (fun i => ∑ j, f i j) := by
  have ht : PF X (fun i j => f i (headEquiv (n i) j)) :=
    fun {_ _ _} he {_} hj => hf he (ECSolve.Integral.Program.head_value hj)
  exact (nsum hn.succ hs.succ ht).congr fun i =>
    Fintype.sum_equiv (headEquiv (n i)) _ _ fun _ => rfl

theorem iprodAx (hn : P X n) (hs : Small X n) {f : ∀ i, Ax (n i) → ℤ}
    (hf : PF X f) : P X (fun i => ∏ j, f i j) := by
  have ht : PF X (fun i j => f i (headEquiv (n i) j)) :=
    fun {_ _ _} he {_} hj => hf he (ECSolve.Integral.Program.head_value hj)
  exact (iprod hn.succ hs.succ ht).congr fun i =>
    Fintype.prod_equiv (headEquiv (n i)) _ _ fun _ => rfl

theorem allAx (hn : P X n) (hs : Small X n) {f : ∀ i, Ax (n i) → Prop}
    [∀ i j, Decidable (f i j)] (hf : PF X (fun i j => decide (f i j))) :
    P X (fun i => decide (∀ j, f i j)) := by
  have ht : PF X (fun i j => decide (f i (headEquiv (n i) j))) :=
    fun {_ _ _} he {_} hj => hf he (ECSolve.Integral.Program.head_value hj)
  apply (allFin hn.succ hs.succ (f:=fun i j => f i (headEquiv (n i) j)) ht).congr
  intro i
  simp only [Equiv.forall_congr_right]

theorem axis_count (hn : P X n) : P X (fun i => Fintype.card (Ax (n i))) :=
  hn.succ.congr (fun _ => axes_card.symm)

theorem axis_small (hs : Small X n) : Small X (fun i => Fintype.card (Ax (n i))) :=
  hs.succ.congr (fun _ => axes_card.symm)

variable {x y : I → GaussianInt}

theorem gauss (hr : P X (fun i => (x i).re)) (hi : P X (fun i => (x i).im)) : P X x :=
  hr.pair hi

theorem re (hx : P X x) : P X (fun i => (x i).re) :=
  P.of_raw hx.raw.left

theorem im (hx : P X x) : P X (fun i => (x i).im) :=
  P.of_raw hx.raw.right

theorem gmul (hx : P X x) (hy : P X y) : P X (fun i => x i * y i) :=
  gauss (((re hx).imul (re hy)).iadd (((P.const X (-1:ℤ)).imul (im hx)).imul (im hy)))
    (((re hx).imul (im hy)).iadd ((im hx).imul (re hy)))

theorem gsum {xs : I → List GaussianInt} (hxs : P X xs) :
    P X (fun i => (xs i).sum) := by
  have h₁ : P X (fun i => (xs i).map fun z => z.re) :=
    hxs.map (fun {_ _ _} _ {_} _ hz => re hz)
  have h₂ : P X (fun i => (xs i).map fun z => z.im) :=
    hxs.map (fun {_ _ _} _ {_} _ hz => im hz)
  refine gauss ((list_isum h₁).congr ?_) ((list_isum h₂).congr ?_)
  · intro i
    induction xs i with
    | nil => rfl
    | cons z zs ih => rw [List.map_cons,List.sum_cons,List.sum_cons,ih]; rfl
  · intro i
    induction xs i with
    | nil => rfl
    | cons z zs ih => rw [List.map_cons,List.sum_cons,List.sum_cons,ih]; rfl

theorem gsumFin (hn : P X n) (hs : Small X n) {f : ∀ i, Fin (n i) → GaussianInt}
    (hf : PF X f) : P X (fun i => ∑ j, f i j) :=
  (gsum (hn.ofFn hs hf)).congr fun _ => List.sum_ofFn

theorem gsumList {A : I → Type} [∀ i, Pack (A i)] {xs : ∀ i, List (A i)}
    (hxs : P X xs) {f : ∀ i, A i → GaussianInt} (hf : PFOnList X xs f) :
    P X (fun i => ((xs i).map (f i)).sum) := gsum (hxs.map hf)

theorem output_code (hn : P X n) (hs : Small X n) (hm : P X m) (ht : Small X m)
    (hx : P X x) : P X (fun i => output (n i) (m i) (x i)) := by
  have ha := (P.const X (2:ℤ)).ipow hn.succ.succ hs.succ.succ
  have hd := (P.const X 2).npow hm.succ ht.succ
  exact ((ha.imul (re hx)).idivNat hd).pair ((ha.imul (im hx)).idivNat hd)

variable {z w : I → Cq}

theorem prod (hz : P X z) (hw : P X w) : P X (fun i => Cq.prod (z i) (w i)) :=
  ((hz.fst.qmul hw.fst).qsub (hz.snd.qmul hw.snd)).pair
    ((hz.fst.qmul hw.snd).qadd (hz.snd.qmul hw.fst))

theorem sub (hz : P X z) (hw : P X w) : P X (fun i => z i - w i) :=
  (hz.fst.qsub hw.fst).pair (hz.snd.qsub hw.snd)

theorem quotient (hz : P X z) (hw : P X w) : P X (fun i => Cq.quotient (z i) (w i)) := by
  have hD := (hw.fst.qmul hw.fst).qadd (hw.snd.qmul hw.snd)
  exact (((hz.fst.qmul hw.fst).qadd (hz.snd.qmul hw.snd)).qdiv hD).pair
    (((hz.snd.qmul hw.fst).qsub (hz.fst.qmul hw.snd)).qdiv hD)

theorem den (hz : P X z) : P X (fun i => Cq.den (z i)) :=
  hz.fst.qden.nmul hz.snd.qden

theorem num (hz : P X z) : P X (fun i => Cq.num (z i)) :=
  gauss (hz.fst.qnum.imul hz.snd.qden.intCast) (hz.snd.qnum.imul hz.fst.qden.intCast)

theorem factor_code (hn : P X n) (hs : Small X n) (hz : P X z) :
    P X (fun i => Cq.factor (n i) (z i)) := by
  have ha := (P.const X (2:ℤ)).ipow (hn.nadd (P.const X 3)) (hs.add (Small.const X 3))
  have hd := (den hz).intCast
  have hh := (P.const X (2:ℤ)).imul hd
  exact gauss (((ha.imul (re (num hz))).iadd hd).idiv hh)
    (((ha.imul (im (num hz))).iadd hd).idiv hh)

theorem term_code (hx : P X x) (hz : P X z) : P X (fun i => Cq.term (x i) (z i)) := by
  have hp := gmul hx (num hz)
  have hd := (P.const X (2:ℤ)).imul (den hz).intCast
  exact gauss ((re hp).idiv hd) ((im hp).idiv hd)

end ECSolve.Gauss.Program
