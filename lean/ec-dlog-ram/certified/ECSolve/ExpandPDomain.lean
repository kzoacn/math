import ECSolve.ExpandPData

/-!
# Polynomial bit programs for the sides and coordinates of a query

Coordinates used to recover integer exponents come from offsets in
the rectangular domain. Each axis can be read separately. No list
of the points of the rectangle is constructed.
-/

namespace ECSolve.Expand.Bits

open ECSolve.TraceCRT.BinaryPT ECIdentity ECIdentity.Digits ECIdentity.Joint

variable {I : Type} {X : I → Tree} {m n d h k : I → ℕ}
    {A C : I → Type} [∀ i, Pack (A i)] [∀ i, Pack (C i)]

structure Block (X : I → Tree) {n : I → ℕ} {A : I → Type} [∀ i, Pack (A i)]
    (e : ∀ i, A i ≃ Fin (n i)) : Prop where
  index : PF X (fun i => (e i : A i → Fin (n i)))
  unindex : PF X (fun i => ((e i).symm : Fin (n i) → A i))

namespace Block

variable {e : ∀ i, A i ≃ Fin (m i)} {f : ∀ i, C i ≃ Fin (n i)}

theorem fin (X : I → Tree) (n : I → ℕ) :
    Block X (fun i => Equiv.refl (Fin (n i))) :=
  ⟨fun {_ _ _} _ {_} h => h, fun {_ _ _} _ {_} h => h⟩

theorem cast (he : Block X e) (h : ∀ i, m i = n i) :
    Block X (fun i => (e i).trans (finCongr (h i))) where
  index := fun {_ _ _} s {_} hx => he.index s hx
  unindex := fun {_ _ σ} s {x} hx =>
    he.unindex s (x := fun j => (finCongr (h (σ j))).symm (x j)) hx

theorem add (he : Block X e) (hf : Block X f) (hm : P X m) :
    Block X (fun i => (Equiv.sumCongr (e i) (f i)).trans finSumFinEquiv) := by
  constructor
  · intro J Y σ s x hx
    apply join (hm.pull s)
    exact hx.sumMap (f := fun i => (e (σ i) : A (σ i) → Fin (m (σ i))))
      (g := fun i => (f (σ i) : C (σ i) → Fin (n (σ i))))
      (fun {_ _ _} t {_} y => he.index (s.trans t) y)
      (fun {_ _ _} t {_} y => hf.index (s.trans t) y)
  · intro J Y σ s x hx
    exact (split (hm.pull s) hx).sumMap
      (f := fun i => ((e (σ i)).symm : Fin (m (σ i)) → A (σ i)))
      (g := fun i => ((f (σ i)).symm : Fin (n (σ i)) → C (σ i)))
      (fun {_ _ _} t {_} y => he.unindex (s.trans t) y)
      (fun {_ _ _} t {_} y => hf.unindex (s.trans t) y)

end Block

theorem axis (hd : P X d) (hh : P X h) (hk : P X k) :
    Block X (fun i => axisEquiv (d i) (h i) (k i)) := by
  have a := Block.fin X k
  have b : Block X (fun i => (finSumFinEquiv : Fin (k i) ⊕ Fin (k i) ≃ Fin (k i+k i))) :=
    ⟨fun {_ _ _} s {_} hx => join (hk.pull s) hx,
     fun {_ _ _} s {_} hx => split (hk.pull s) hx⟩
  exact ((Block.fin X d).add ((Block.fin X h).add (a.add b hk) hh) hd).cast _

variable {B K : I → ℕ} {w u : ∀ i, Word (B i) (d i)}
    {v : ∀ i, Pullback.Forms (B i) (d i)} {r : ∀ i, Request (w i)}

theorem digitSides (hB : P X B) (hu : PF X u) {l : ∀ i, Fin (d i)} (hl : P X l) :
    PF X (fun i => digitLimits (u i) (l i)) := by
  intro J Y σ s j hj
  have hv := (hu s hj).finVal.intCast
  have hz := P.const Y (0 : ℤ)
  exact (hj.finVal.nlt (hl.pull s).finVal).ite (hz.pair (hB.pull s).intCast)
    ((hj.eq (hl.pull s)).ite (hz.pair (hu s (hl.pull s)).finVal.intCast)
      (hv.pair (hv.iadd (P.const Y (1 : ℤ)))))

theorem upper_sides {s : I → Fin 4} (hK : P X K) (hs : P X s) :
    P X (fun i => firstLimits (K i) (s i)) :=
  (hs.finVal.nlt (P.const X 2)).ite
    ((P.const X (0 : ℤ)).pair (hK.intCast.iadd (P.const X (1 : ℤ))))
    (hK.intCast.ineg.pair (hK.intCast.iadd (P.const X (2 : ℤ))))

theorem middle_sides {s : I → Fin 4} (hK : P X K) (hs : P X s) :
    P X (fun i => secondLimits (K i) (s i)) :=
  (hs.finVal.nlt (P.const X 2)).ite
    ((P.const X (0 : ℤ)).pair (hK.intCast.iadd (P.const X (1 : ℤ))))
    ((P.const X (1 : ℤ)).pair (hK.intCast.iadd (P.const X (1 : ℤ))))

theorem lower_sides {s : I → Fin 4} {b : I → ℕ} (hK : P X K) (hb : P X b) (hs : P X s) :
    P X (fun i => thirdLimits (K i) (b i) (s i)) :=
  (hs.finVal.nlt (P.const X 2)).ite
    ((P.const X (0 : ℤ)).pair hb.intCast)
    ((P.const X (0 : ℤ)).pair (hK.intCast.iadd (P.const X (1 : ℤ))))

theorem elim {f : ∀ i, A i → ℤ × ℤ} {g : ∀ i, C i → ℤ × ℤ}
    (hf : PF X f) (hg : PF X g) :
    PF X (fun i => Sum.elim (f i) (g i)) := by
  intro J Y σ s x hx
  exact hx.sumElim (f := fun i => f (σ i)) (g := fun i => g (σ i))
    (fun {_ _ _} t {_} y => hf (s.trans t) y)
    (fun {_ _ _} t {_} y => hg (s.trans t) y)

namespace Entry

variable (a : Entry X K w u v r)
include a

theorem axes : Block X (fun i => (boxDomain (K i) (u i) (r i)).axis) :=
  axis a.pd a.hCount a.kCount

theorem sides : PF X (fun i => limits (K i) (Edge.ordinaryCount (w i) (r i).2.1.val)
    (mult (w i) (r i).2.1) (r i).2.2 (u i) (r i).1) := by
  unfold limits
  apply elim
  · exact digitSides a.pB a.endWord a.digit
  apply elim
  · intro J Y σ s _ _
    have t := (a.pK.pull s).intCast
    exact t.ineg.pair (t.iadd (P.const Y (2 : ℤ)))
  apply elim
  · intro J Y σ s _ hj
    exact upper_sides (a.pK.pull s) (a.mode s hj)
  apply elim
  · intro J Y σ s _ hj
    exact middle_sides (a.pK.pull s) (a.mode s hj)
  · intro J Y σ s _ hj
    exact lower_sides (a.pK.pull s) (a.multiplier s hj) (a.mode s hj)

theorem length : PF X (fun i => (boxDomain (K i) (u i) (r i)).length) := by
  intro J Y σ s j hj
  have hl := a.sides s (a.axes.unindex s hj)
  exact (hl.snd.isub hl.fst).itoNat

theorem domain : Scalar.PDomain X (fun i => boxDomain (K i) (u i) (r i)) :=
  ⟨a.dim, a.dimSmall, a.length⟩

variable {x : ∀ i, Fin (dimension (r i)) → ℤ}

theorem point (hx : PF X x) :
    PF X (fun i => (boxDomain (K i) (u i) (r i)).point (x i)) := by
  intro J Y σ s j hj
  exact (a.sides s hj).fst.iadd (hx s (a.axes.index s hj))

theorem read_digits (hx : PF X x) :
    PF X (fun i => (readPoint (u i) ((boxDomain (K i) (u i) (r i)).point (x i))).1) := by
  intro J Y σ s j hj
  have h := (a.point hx s hj.inl).itoNat
  refine ((h.nlt (a.pB.pull s)).ite h (a.endWord s hj).finVal).of_encode fun t => ?_
  simp only [readPoint, encode_nat, encode_fin]
  split <;> rfl

theorem read_ordinary (hx : PF X x) :
    PF X (fun i => (readPoint (u i) ((boxDomain (K i) (u i) (r i)).point (x i))).2.1) := by
  intro J Y σ s j hj
  exact a.point hx s hj.inl.inr

theorem read_quotient (hx : PF X x) :
    PF X (fun i => (readPoint (u i) ((boxDomain (K i) (u i) (r i)).point (x i))).2.2) := by
  intro J Y σ s j hj
  exact (a.point hx s hj.inl.inr.inr).pair
    ((a.point hx s hj.inl.inr.inr.inr).itoNat.pair (a.point hx s hj.inr.inr.inr.inr).itoNat)

end Entry
end ECSolve.Expand.Bits
