import ECSolve.ExpandPIndex
import ECSolve.ExpandOrdered
import ECSolve.ColumnsBitsForms

/-!
# Binary programs for the digit and edge data

Only the schedules, digit words, and programs for affine forms are
needed. The small bounds below are numerical bounds on the padded
input, including the number of candidate interpolation nodes.
-/

namespace ECSolve.Expand.Bits

open ECSolve.TraceCRT.BinaryPT ECIdentity ECIdentity.Digits

variable {I J : Type} {X : I → Tree} {Y : J → Tree} {σ : J → I}
    {B d K : I → ℕ} {w u : ∀ i, Word (B i) (d i)}
    {v : ∀ i, Pullback.Forms (B i) (d i)} {r : ∀ i, Request (w i)}

structure Input (X : I → Tree) {B d : I → ℕ} (K : I → ℕ)
    (w u : ∀ i, Word (B i) (d i)) (v : ∀ i, Pullback.Forms (B i) (d i)) : Prop where
  pB : P X B
  pd : P X d
  pK : P X K
  sB : Small X B
  sd : Small X d
  sK : Small X K
  word : PF X w
  endWord : PF X u
  forms : Columns.Bits.FormsP X v

namespace Input

variable (a : Input X K w u v)

theorem pull (a : Input X K w u v) (s : Sub X Y σ) :
    Input Y (K ∘ σ) (fun j => w (σ j)) (fun j => u (σ j)) (fun j => v (σ j)) where
  pB := a.pB.pull s
  pd := a.pd.pull s
  pK := a.pK.pull s
  sB := a.sB.pull s
  sd := a.sd.pull s
  sK := a.sK.pull s
  word := fun {_ _ _} t {_} hx => a.word (s.trans t) hx
  endWord := fun {_ _ _} t {_} hx => a.endWord (s.trans t) hx
  forms := fun {_ _ _} t {_ _ _ _} ha hb hz hr => a.forms (s.trans t) ha hb hz hr

include a

theorem schedule : P X (fun i => Digits.schedule (w i)) :=
  Columns.Bits.schedule a.pd a.sd a.word

theorem endpoint {j : I → ℕ} (hj : P X j) : P X (fun i => Digits.endpoint (w i) (j i)) :=
  Columns.Bits.endpoint a.pB a.pd a.sd a.word hj

theorem height : P X (fun i => edgeH (B i) (d i)) :=
  ((P.const X 100).nmul (a.pd.succ.npow_const 3)).nmul (a.pB.npow_const 2)

theorem heightSmall : Small X (fun i => edgeH (B i) (d i)) :=
  ((Small.const X 100).mul (a.sd.succ.pow 3)).mul (a.sB.pow 2)

theorem external : P X (fun i => edgeExternal (B i) (d i)) :=
  (((P.const X 20).nmul a.pd).nmul (a.pB.npow_const 2)).nmul (a.height.npow_const 2)

theorem externalSmall : Small X (fun i => edgeExternal (B i) (d i)) :=
  (((Small.const X 20).mul a.sd).mul (a.sB.pow 2)).mul (a.heightSmall.pow 2)

theorem shift : P X (fun i => edgeShift (B i) (d i) (K i)) :=
  ((((P.const X 4).nmul a.pd).nadd a.pd).nmul
    ((((P.const X 1).nadd (a.pB.nmul a.height)).nadd a.pK).npow_const 2)).nadd a.external

theorem shiftSmall : Small X (fun i => edgeShift (B i) (d i) (K i)) :=
  ((((Small.const X 4).mul a.sd).add a.sd).mul
    ((((Small.const X 1).add (a.sB.mul a.heightSmall)).add a.sK).pow 2)).add a.externalSmall

theorem degree : P X (fun i => edgeDegree (B i) (d i) (K i)) :=
  ((P.const X 2).nadd ((P.const X 3).nmul (tagSize a.pd))).nmul a.shift

theorem degreeSmall : Small X (fun i => edgeDegree (B i) (d i) (K i)) :=
  ((Small.const X 2).add ((Small.const X 3).mul (tagSmall a.sd))).mul a.shiftSmall

theorem side : P X (fun i => 2*K i+B i+2) :=
  (((P.const X 2).nmul a.pK).nadd a.pB).nadd (P.const X 2)

theorem sideSmall : Small X (fun i => 2*K i+B i+2) :=
  (((Small.const X 2).mul a.sK).add a.sB).add (Small.const X 2)

theorem count : P X (fun i => edgeNodes (B i) (d i) (K i)) :=
  (a.pK.succ.nmul a.degree).succ

theorem countSmall : Small X (fun i => edgeNodes (B i) (d i) (K i)) :=
  (a.sK.succ.mul a.degreeSmall).succ

theorem scan : P X (fun i => edgeScan (B i) (d i) (K i)) :=
  a.count.nadd (a.pK.succ.nmul (slotSize a.pd))

theorem scanSmall : Small X (fun i => edgeScan (B i) (d i) (K i)) :=
  a.countSmall.add (a.sK.succ.mul (slotSmall a.sd))

theorem access {m n : I → ℕ} {z : ∀ i, Word (B i) (d i)}
    (hm : P X m) (hn : P X n) (hz : PF X z) :
    PF X (fun i => v i (m i) (n i) (z i)) := by
  intro J Y σ s j hj
  exact a.forms s (hm.pull s) (hn.pull s) (fun {_ _ _} t {_} y => hz (s.trans t) y) hj

end Input

structure Entry (X : I → Tree) {B d : I → ℕ} (K : I → ℕ) (w u : ∀ i, Word (B i) (d i))
    (v : ∀ i, Pullback.Forms (B i) (d i)) (r : ∀ i, Request (w i)) : Prop
    extends Input X K w u v where
  digit : P X (fun i => (r i).1)
  step : P X (fun i => (r i).2.1)
  mode : PF X (fun i => (r i).2.2)

namespace Entry

variable (a : Entry X K w u v r)

theorem pull (a : Entry X K w u v r) (s : Sub X Y σ) :
    Entry Y (K ∘ σ) (fun j => w (σ j)) (fun j => u (σ j)) (fun j => v (σ j))
      (fun j => r (σ j)) where
  toInput := a.toInput.pull s
  digit := a.digit.pull s
  step := a.step.pull s
  mode := fun {_ _ _} t {_} hx => a.mode (s.trans t) hx

include a

theorem piece : P X (fun i => Digits.piece (w i) (r i).2.1.val) :=
  Columns.Bits.piece a.pd a.sd a.word a.step.finVal

theorem hCount : P X (fun i => Edge.ordinaryCount (w i) (r i).2.1.val) := by
  refine ((P.const X 1).nadd ((P.const X 2).nmul
    (a.toInput.schedule.length.nsub (P.const X 1)))).congr fun i => ?_
  rw [Edge.ordinaryCount_eq, rest_card (r i).2.1.isLt]

theorem kCount : P X (fun i => Edge.quotientCount (w i) (r i).2.1.val) :=
  ((P.const X 1).nadd a.piece.snd).congr fun _ => (Edge.quotientCount_eq _ _).symm

theorem hSmall : Small X (fun i => Edge.ordinaryCount (w i) (r i).2.1.val) :=
  ((Small.const X 4).mul a.sd).mono fun i =>
    (Edge.counts (r i).2.1.isLt).1.trans (Nat.sub_le _ _)

theorem kSmall : Small X (fun i => Edge.quotientCount (w i) (r i).2.1.val) :=
  a.sd.mono fun i => (Edge.counts (r i).2.1.isLt).2.1

theorem dim : P X (fun i => dimension (r i)) :=
  (a.pd.nadd a.hCount).nadd ((P.const X 3).nmul a.kCount)

theorem dimSmall : Small X (fun i => dimension (r i)) :=
  ((Small.const X 8).mul a.sd).mono fun i => (dimension_le (r i)).trans (Nat.sub_le _ _)

theorem rest : ReadOrder X (fun i => restOrder (r i).2.1.isLt) := by
  constructor
  intro J Y σ s j hj
  exact (hj.finVal.nlt (a.step.pull s).finVal).ite hj.finVal
    (hj.finVal.nadd (P.const Y 2))

theorem ordinary : ReadOrder X (fun i => ordinaryOrder (w i) (r i).2.1) :=
  ((ReadOrder.one X).sum (a.rest.prod (ReadOrder.two X) (P.const X 2)) (P.const X 1)).cast _

omit a in
theorem quotient : ReadOrder X (fun i => quotientOrder (w i) (r i).2.1) := by
  have ht : ReadOrder X (fun i => rangeOrder (Digits.piece (w i) (r i).2.1.val).2) :=
    ⟨fun {_ _ _} _ {_} hx => hx⟩
  exact ((ReadOrder.one X).sum ht (P.const X 1)).cast _

theorem ordinary_arg {j : ∀ i, Fin (Edge.ordinaryCount (w i) (r i).2.1.val)} (hj : P X j) :
    P X (fun i => ordinaryArg (w i) (r i).2.1 (j i)) := by
  have ht : P X (fun i => ordinaryOrder (w i) (r i).2.1 (j i)) := a.ordinary.read (.self X) hj
  apply ht.sumCases
  · intro J Y σ s b he _
    have h := (a.toInput.endpoint a.step.finVal.succ).nadd (a.toInput.endpoint a.step.finVal)
    exact ((h.pull s).pair (P.const Y 2)).congr fun i => by
      unfold ordinaryArg
      rw [he i]
      rfl
  · intro J Y σ s b he hb
    exact (((a.toInput.pull s).endpoint hb.fst.subtypeVal).pair (P.const Y 1)).congr fun i => by
      unfold ordinaryArg
      rw [he i]
      rfl

theorem quotient_arg {j : ∀ i, Fin (Edge.quotientCount (w i) (r i).2.1.val)} (hj : P X j) :
    P X (fun i => quotientArg (w i) (r i).2.1 (j i)) := by
  have ht : P X (fun i => quotientOrder (w i) (r i).2.1 (j i)) :=
    (quotient (X := X) (r := r)).read (.self X) hj
  apply ht.sumCases
  · intro J Y σ s b he _
    exact (a.piece.pull s).congr fun i => by unfold quotientArg; rw [he i]; rfl
  · intro J Y σ s b he hb
    exact ((a.pB.pull s).pair hb.subtypeVal).congr fun i => by
      unfold quotientArg
      rw [he i]
      rfl

theorem multiplier : PF X (fun i => mult (w i) (r i).2.1) := by
  intro J Y σ s j hj
  exact ((a.pull s).quotient_arg hj).fst

theorem quotient_power {j : ∀ i, Fin (Edge.quotientCount (w i) (r i).2.1.val)} :
    Small X (fun i => (quotientArg (w i) (r i).2.1 (j i)).2) := by
  apply a.sd.mono
  intro i
  have hb := (piece_bound (r i).2.1.isLt).2.2.2
  unfold quotientArg
  cases quotientOrder (w i) (r i).2.1 (j i) with
  | inl _ => exact hb.le
  | inr p => exact (Finset.mem_range.mp p.property).le.trans hb.le

theorem ordinary_index {j : ∀ i, Fin (Edge.ordinaryCount (w i) (r i).2.1.val)}
    {z : ∀ i, Word (B i) (d i)} (hj : P X j) (hz : PF X z) :
    PF X (fun i => ordinaryIndex (w i) (r i).2.1 (v i) (j i) (z i)) :=
  a.toInput.access (a.ordinary_arg hj).fst (a.ordinary_arg hj).snd hz

theorem quotient_index {j : ∀ i, Fin (Edge.quotientCount (w i) (r i).2.1.val)}
    {z : ∀ i, Word (B i) (d i)} (hj : P X j) (hz : PF X z) :
    PF X (fun i => quotientIndex (w i) (r i).2.1 (v i) (j i) (z i)) :=
  a.toInput.access (a.pB.npow (a.quotient_arg hj).snd a.quotient_power) (P.const X 0) hz

end Entry
end ECSolve.Expand.Bits
