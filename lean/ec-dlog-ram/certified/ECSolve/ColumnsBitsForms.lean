import ECSolve.ColumnsBitsDigits

/-!
# Computing any requested component of an affine index form

All sums below range over the digit positions or the columns. Even a
multiplier exceeding one radix word is handled by ordinary integer
operations on its binary code.
-/

namespace ECSolve.Columns.Bits
open ECSolve.TraceCRT.BinaryPT ECIdentity ECIdentity.Digits

variable {I : Type} {X : I → Tree} {B d m u : I → ℕ}
    {z : ∀ i, Word (B i) (d i)} {h : ∀ i, Col (d i) → ℕ}
    {r : ∀ i, Col (d i)} {k : ∀ i, Fin (d i)}

theorem coeff (hB : P X B) (hd : P X d) (hs : Small X d)
    (hpos : ∀ i, 0 < d i) (hm : P X m) (hk : P X k) :
    P X (fun i => Columns.coeff (B i) (hpos i) (m i) (k i)) := by
  have hn := hB.npow hd hs
  have hi := hB.npow hk.finVal (hs.mono fun i => (k i).isLt.le)
  have ht : P X (fun i => top (hpos i)) := hd.nsub (P.const X 1)
  exact (((hm.nmod hn).ndiv hi).nmod hB).nadd
    ((hk.eq ht).ite ((hm.ndiv hn).nmul hB) (P.const X 0))

theorem convolution {a : ∀ i, Fin (d i) → ℕ} {j : ∀ i, Fin (2*d i-1)}
    (hd : P X d) (hs : Small X d) (ha : PF X a) (hz : PF X z) (hj : P X j) :
    P X (fun i => Digits.convolution (a i) (z i) (j i)) := by
  unfold Digits.convolution
  apply sumFinNat hd hs
  intro J Y σ f i hi
  apply sumFinNat (hd.pull f) (hs.pull f)
  intro L Z τ g k hk
  have h := f.trans g
  exact (((hi.pull g).finVal.nadd hk.finVal).eq (hj.pull h).finVal).ite
    (((ha f hi).pull g).nmul (hz h hk).finVal) (P.const Z 0)

theorem raw {a : ∀ i, Fin (d i) → ℕ} (hd : P X d) (hs : Small X d)
    (ha : PF X a) (hz : PF X z) (hr : P X r) :
    P X (fun i => Digits.raw (a i) (z i) (r i)) := by
  apply hr.sumCases
  · intro J Y σ f j he hj
    exact (convolution (hd.pull f) (hs.pull f) (ha.pull f) (hz.pull f) hj).intCast.congr
      fun i => by rw [he i]; rfl
  · intro J Y σ f j he hj
    exact (ha f hj).intCast.ineg.congr fun i => by rw [he i]; rfl

theorem pulse {q : I → ℤ} (hpos : ∀ i, 0 < d i) (hq : P X q) (hr : P X r) :
    P X (fun i => Digits.pulse (first (hpos i)) (q i) (r i)) :=
  (hr.eq (first_col hpos)).ite hq (P.const X (0 : ℤ))

theorem coords {a : ∀ i, Fin (d i) → ℕ} (hd : P X d) (hs : Small X d)
    (hpos : ∀ i, 0 < d i) (ha : PF X a) (hu : P X u) (hz : PF X z) (hr : P X r) :
    P X (fun i => Digits.coords (hpos i) (a i) (u i) (z i) (r i)) :=
  (raw hd hs ha hz hr).iadd (pulse hpos hu.intCast hr)

theorem adjust {v : ∀ i, Col (d i) → ℤ} (hd : P X d) (hs : Small X d)
    (hpos : ∀ i, 0 < d i) (hh : PF X h) (hv : PF X v) (hr : P X r) :
    P X (fun i => Digits.adjust (first (hpos i)) (h i) (v i) (r i)) := by
  have hc : P X (fun i => correction (h i) (v i)) := by
    unfold correction
    apply sumCol hd hs
    intro J Y σ f j hj
    exact (hv f hj).imul (hh f hj).intCast
  exact (hv.apply hr).iadd (pulse hpos hc.ineg hr)

theorem forms (hB : P X B) (hd : P X d) (hs : Small X d)
    (hpos : ∀ i, 0 < d i) (hh : PF X h) (hm : P X m) (hu : P X u)
    (hz : PF X z) (hr : P X r) :
    P X (fun i => Columns.forms (B i) (hpos i) (h i) (m i) (u i) (z i) (r i)) := by
  unfold Columns.forms
  refine adjust hd hs hpos hh ?_ hr
  intro J Y σ f a ha
  refine coords (hd.pull f) (hs.pull f) (fun j => hpos (σ j)) ?_
    (hu.pull f) (hz.pull f) ha
  intro L Z τ g b hb
  have ht := f.trans g
  exact coeff (hB.pull ht) (hd.pull ht) (hs.pull ht) (fun j => hpos (σ (τ j))) (hm.pull ht) hb

/-- The query can be issued after an arbitrary polynomially computed
change of input, including inside another loop. -/
def FormsP (X : I → Tree) {B d : I → ℕ} (v : ∀ i, Pullback.Forms (B i) (d i)) : Prop :=
  ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
    ∀ {a b : J → ℕ} {z : ∀ j, Word (B (σ j)) (d (σ j))} {r : ∀ j, Col (d (σ j))},
      P Y a → P Y b → PF Y z → P Y r →
        P Y (fun j => v (σ j) (a j) (b j) (z j) (r j))

theorem formsFn (hB : P X B) (hd : P X d) (hs : Small X d)
    (hpos : ∀ i, 0 < d i) (hh : PF X h) :
    FormsP X (fun i => Columns.forms (B i) (hpos i) (h i)) := by
  intro J Y σ f a b z r ha hb hz hr
  exact forms (hB.pull f) (hd.pull f) (hs.pull f) (fun t => hpos (σ t))
    (hh.pull f) ha hb hz hr

end ECSolve.Columns.Bits
