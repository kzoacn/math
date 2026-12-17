import ECSolve.ExpandOrder
import ECSolve.ScalarPIterate
import ECSolve.ColumnsBitsDigits

/-!
# Binary programs for the coordinate and slot indices

All bounds are uniform in the lengths of the blocks. The inverses of
integer indices use a comparison for a disjoint sum, and division with
remainder for a product.
-/

namespace ECSolve.Expand.Bits

open ECSolve.TraceCRT.BinaryPT ECIdentity ECIdentity.Digits

variable {I : Type} {X : I → Tree} {m n d : I → ℕ}
    {A B : I → Type} [∀ i, Pack (A i)] [∀ i, Pack (B i)]

theorem by_cases_p {p : I → Prop} [∀ i, Decidable (p i)] {z : ∀ i, A i}
    (hp : P X (fun i => decide (p i)))
    (ht : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      (∀ j, p (σ j)) → P Y (fun j => z (σ j)))
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      (∀ j, ¬ p (σ j)) → P Y (fun j => z (σ j))) :
    P X z := by
  apply hp.boolCases
  · intro J Y σ h he
    exact ht h (fun j => of_decide_eq_true (he j))
  · intro J Y σ h he
    exact hf h (fun j => of_decide_eq_false (he j))

theorem split {a : ∀ i, Fin (m i + n i)} (hm : P X m) (ha : P X a) :
    P X (fun i => finSumFinEquiv.symm (a i) : ∀ i, Fin (m i) ⊕ Fin (n i)) := by
  apply by_cases_p (ha.finVal.nlt hm)
  · intro J Y σ s ht
    have h := (ha.pull s).finVal.finMk (n := fun j => m (σ j)) ht
    apply (h.inl (B := fun j => Fin (n (σ j)))).congr
    intro j
    rw [Equiv.eq_symm_apply]
    exact Fin.ext rfl
  · intro J Y σ s hf
    have he (j) : (a (σ j)).val - m (σ j) < n (σ j) := by have := hf j; omega
    have h := ((ha.pull s).finVal.nsub (hm.pull s)).finMk he
    apply (h.inr (A := fun j => Fin (m (σ j)))).congr
    intro j
    rw [Equiv.eq_symm_apply]
    exact Fin.ext (Nat.add_sub_of_le (le_of_not_gt (hf j)))

theorem join {a : ∀ i, Fin (m i) ⊕ Fin (n i)} (hm : P X m) (ha : P X a) :
    P X (fun i => finSumFinEquiv (a i)) := by
  apply ha.sumCases
  · intro J Y σ s b he hb
    exact hb.finVal.of_encode fun j => by rw [he]; rfl
  · intro J Y σ s b he hb
    exact ((hm.pull s).nadd hb.finVal).of_encode fun j => by rw [he]; rfl

theorem separate {a : ∀ i, Fin (m i * n i)} (hn : P X n) (ha : P X a) :
    P X (fun i => finProdFinEquiv.symm (a i) : ∀ i, Fin (m i) × Fin (n i)) :=
  (ha.finVal.ndiv hn).pair (ha.finVal.nmod hn)

theorem combine {a : ∀ i, Fin (m i) × Fin (n i)} (hn : P X n) (ha : P X a) :
    P X (fun i => finProdFinEquiv (a i)) :=
  ha.snd.finVal.nadd (hn.nmul ha.fst.finVal)

structure ReadOrder (X : I → Tree) {n : I → ℕ} {A : I → Type} [∀ i, Pack (A i)]
    (e : ∀ i, Fin (n i) ≃ A i) : Prop where
  read : PF X fun i => (e i : Fin (n i) → A i)

namespace ReadOrder

variable {e : ∀ i, Fin (m i) ≃ A i} {f : ∀ i, Fin (n i) ≃ B i}

theorem refl (X : I → Tree) (n : I → ℕ) :
    ReadOrder X (fun i => Equiv.refl (Fin (n i))) :=
  ⟨fun {_ _ _} _ {_} h => h⟩

theorem one (X : I → Tree) : ReadOrder X (fun _ => finOneEquiv) := by
  constructor
  intro J Y σ _ x _
  exact P.unit Y

theorem two (X : I → Tree) : ReadOrder X (fun _ => finTwoEquiv) := by
  constructor
  intro J Y σ _ x hx
  refine (hx.finVal.eq (P.const Y 1)).congr fun j => ?_
  change decide ((x j).val = 1) = finTwoEquiv (x j)
  generalize x j = t
  fin_cases t <;> decide

theorem cast (he : ReadOrder X e) (h : ∀ i, n i = m i) :
    ReadOrder X (fun i => (finCongr (h i)).trans (e i)) :=
  ⟨fun {_ _ σ} s {x} hx => he.read s (x := fun j => finCongr (h (σ j)) (x j)) hx⟩

theorem sum (he : ReadOrder X e) (hf : ReadOrder X f) (hm : P X m) :
    ReadOrder X (fun i => sumOrder (e i) (f i)) := by
  constructor
  intro J Y σ s a ha
  exact (split (hm.pull s) ha).sumMap (f := fun i => (e (σ i) : Fin (m (σ i)) → A (σ i)))
    (g := fun i => (f (σ i) : Fin (n (σ i)) → B (σ i)))
    (fun {_ _ _} t {_} hx => he.read (s.trans t) hx)
    (fun {_ _ _} t {_} hx => hf.read (s.trans t) hx)

theorem prod (he : ReadOrder X e) (hf : ReadOrder X f) (hn : P X n) :
    ReadOrder X (fun i => prodOrder (e i) (f i)) := by
  constructor
  intro J Y σ s a ha
  have hb := separate (hn.pull s) ha
  exact (he.read s hb.fst).pair (hf.read s hb.snd)

theorem list (he : ReadOrder X e) (hm : P X m) (hs : Small X m) :
    P X (fun i => (Dense.Order.map (e i) (Dense.Order.fin (m i))).list) :=
  (hm.finRange hs).map (f := fun i => (e i : Fin (m i) → A i))
    (fun {_ _ _} s {_} _ hx => he.read s hx)

theorem enumerable (he : ReadOrder X e) (hm : P X m) (hs : Small X m) :
    Scalar.PEnumerable X A :=
  ⟨_,he.list hm hs,fun i =>
    let o := Dense.Order.map (e i) (Dense.Order.fin (m i))
    ⟨o.distinct,o.full⟩⟩

end ReadOrder

theorem colSize (hd : P X d) : P X (fun i => 3*d i-1) :=
  ((P.const X 3).nmul hd).nsub (P.const X 1)

theorem colSmall (hs : Small X d) : Small X (fun i => 3*d i-1) :=
  ((Small.const X 3).mul hs).sub _

theorem labelSize (hd : P X d) : P X (fun i => Edge.labelCount (d i)) :=
  ((colSize hd).nadd ((colSize hd).npow_const 2)).congr fun _ => (Edge.labelCount_eq _).symm

theorem tagSize (hd : P X d) : P X (fun i => edgeTags (d i)) :=
  ((P.const X 3).nadd ((P.const X 3).nmul (colSize hd))).nadd
    ((P.const X 2).nmul ((colSize hd).npow_const 2))

theorem tagSmall (hs : Small X d) : Small X (fun i => edgeTags (d i)) :=
  ((Small.const X 3).add ((Small.const X 3).mul (colSmall hs))).add
    ((Small.const X 2).mul ((colSmall hs).pow 2))

theorem slotSize (hd : P X d) : P X (fun i => edgeSlots (d i)) :=
  (P.const X 1).nadd ((P.const X 2).nmul (tagSize hd))

theorem slotSmall (hs : Small X d) : Small X (fun i => edgeSlots (d i)) :=
  (Small.const X 1).add ((Small.const X 2).mul (tagSmall hs))

theorem columns (hd : P X d) : ReadOrder X (fun i => colOrder (d i)) := by
  constructor
  intro J Y σ s a ha
  apply split (Columns.Bits.leftSize (hd.pull s))
  exact ha

theorem labels (hd : P X d) : ReadOrder X (fun i => labelOrder (d i)) := by
  have c := columns hd
  exact (c.sum (c.prod c (colSize hd)) (colSize hd)).cast _

theorem tags (hd : P X d) : ReadOrder X (fun i => tagOrder (d i)) := by
  have c := columns hd
  have n := colSize hd
  have e := (c.prod c n).sum (ReadOrder.refl X (fun i => Edge.labelCount (d i))) (n.nmul n)
  exact ((ReadOrder.refl X (fun _ => 3)).sum (c.sum (c.sum e n) n) (P.const X 3)).cast _

theorem slotIndex (hd : P X d) : ReadOrder X (fun i => slotOrder (d i)) := by
  have t := tags hd
  exact ((ReadOrder.one X).sum (t.sum t (tagSize hd)) (P.const X 1)).cast _

theorem slots_program (hd : P X d) (hs : Small X d) : P X (fun i => (slots (d i)).list) :=
  (slotIndex hd).list (slotSize hd) (slotSmall hs)

theorem slotEnumerable (hd : P X d) (hs : Small X d) :
    Scalar.PEnumerable X (fun i => EdgeSlot (d i)) :=
  (slotIndex hd).enumerable (slotSize hd) (slotSmall hs)

end ECSolve.Expand.Bits
