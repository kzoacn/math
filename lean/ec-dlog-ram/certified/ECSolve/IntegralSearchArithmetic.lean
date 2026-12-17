import ECSolve.IntegralSearchList
import ECSolve.DetPoly
import ECSolve.ScalarLists
import ECSolve.TraceCRTScale

/-!
# Computing the integer branches of an ellipsoid

The determinant programs compute the leading and replaced minors by
rational elimination. The only enumeration at a node is the inclusive
integer interval of children. Its length is charged to the original
extension count.
-/

namespace ECSolve.Integral.Ellipsoid

open Finset BinaryEC.Enumeration ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open ECSolve.Scalar (list_isum list_iprod)
open ECSolve.Integral.Program (fin_entry)

variable {I : Type} {X : I → Tree} {r k a b N Q : I → ℕ}
    {E : ∀ i, IntData (r i)} {x : ∀ i, Point (k i)}
    {j : ∀ i, Fin (k i)} {s t z : I → ℤ}

/-- Only tagged scalar fields and random access to the integer entries
are required. The infinite zero extension needs no stored table. -/
structure Data (X : I → Tree) {r : I → ℕ} (E : ∀ i, IntData (r i)) : Prop where
  rank : P X r
  small : Small X r
  denom : P X (fun i => (E i).D)
  radius : P X (fun i => (E i).S)
  matrix : PF₂ X (fun i => (E i).U)
  center : PF X (fun i => (E i).C)

theorem Data.pull (h : Data X E)
    {J : Type} {Y : J → Tree} {σ : J → I} (he : BinaryPT.Sub X Y σ) :
    Data Y (fun t => E (σ t)) :=
  ⟨h.rank.pull he, h.small.pull he, h.denom.pull he, h.radius.pull he,
    fun {_ _ _} ht {_ _} ha hb => h.matrix (he.trans ht) ha hb,
    fun {_ _ _} ht {_} ha => h.center (he.trans ht) ha⟩

theorem child_program (hz : P X z) (hx : P X x) :
    P X (fun i => child (z i) (x i)) := by
  have hl : P X (fun i => List.ofFn (x i)) := hx
  change P X (fun i => List.ofFn (child (z i) (x i)))
  exact (hz.cons hl).congr fun i => by
    rw [List.ofFn_succ (f := child (z i) (x i))]
    simp only [child, Fin.cons_zero, Fin.cons_succ]

theorem sum_program (hk : P X k) (hs : Small X k) {f : ∀ i, Fin (k i) → ℤ}
    (hf : PF X f) : P X (fun i => ∑ a, f i a) :=
  (list_isum (hk.ofFn hs hf)).congr fun _ => List.sum_ofFn

theorem product_program (hk : P X k) (hs : Small X k) {f : I → ℕ → ℤ}
    (hf : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, BinaryPT.Sub X Y σ →
      ∀ {j : J → ℕ}, (∀ t, j t < k (σ t)) → P Y j → P Y (fun t => f (σ t) (j t))) :
    P X (fun i => ∏ j ∈ range (k i), f i j) := by
  apply (list_iprod (hk.tabulate hs hf)).congr
  intro i
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range]

theorem scaled_int (ht : P X t) (hz : P X z) (hs : P X s) :
    P X (fun i => IntData.scaledInt (t i) (z i) (s i)) :=
  (ht.idiv hs).imul hz

theorem int_power (ht : P X t) (n : ℕ) : P X (fun i => t i ^ n) :=
  ht.ipow (P.const X n) (Small.const X n)

theorem Data.lead (h : Data X E) (ha : P X a) (hs : Small X a) :
    P X (fun i => leadingDet (E i).U (a i)) := by
  unfold leadingDet
  refine ECSolve.Det.idet_small ha hs ?_
  intro J Y σ he u v hu hv
  exact h.matrix he hu.finVal hv.finVal

theorem Data.replace (h : Data X E) (ha : P X a) (hb : P X b) (hs : Small X b) :
    P X (fun i => replacedDet (E i).U (a i) (b i)) := by
  unfold replacedDet
  refine ECSolve.Det.idet_small hb.succ hs.succ ?_
  intro J Y σ he u v hu hv
  have hw := (hu.finVal.eq (hb.pull he)).ite (ha.pull he) hu.finVal
  exact h.matrix he hw hv.finVal

theorem Data.scale (h : Data X E) : P X (fun i => (E i).T) := by
  unfold IntData.T commonDen
  refine h.denom.imul (product_program h.rank.succ h.small.succ ?_)
  intro J Y σ he a ha hp
  exact (h.pull he).lead hp ((h.small.pull he).mono fun j => Nat.le_of_lt_succ (ha j))

theorem Data.mu (h : Data X E) (ha : P X a) (hb : P X b) (hs : Small X b) :
    P X (fun i => (E i).mu (a i) (b i)) :=
  scaled_int h.scale (h.replace ha hb hs) (h.lead hb.succ hs.succ)

theorem Data.diagonal (h : Data X E) (ha : P X a) (hs : Small X a) :
    P X (fun i => (E i).diagonal (a i)) :=
  scaled_int h.scale (h.lead ha.succ hs.succ) (h.denom.imul (h.lead ha hs))

theorem Data.reciprocal (h : Data X E) (ha : P X a) (hs : Small X a) :
    P X (fun i => (E i).reciprocal (a i)) :=
  scaled_int h.scale (h.denom.imul (h.lead ha hs)) (h.lead ha.succ hs.succ)

theorem Data.centre (h : Data X E) (ha : P X a) :
    P X (fun i => (E i).centre (a i)) :=
  scaled_int h.scale (h.center (BinaryPT.Sub.self X) ha) h.denom

theorem Data.shift (h : Data X E) (hk : P X k) (hs : Small X k)
    (hj : P X j) (hx : P X x) : P X (fun i => (E i).shift (j i) (x i)) := by
  have hoff := h.rank.nsub hk
  have hj' := hoff.nadd hj.finVal
  have hs' := (h.small.sub k).add (hs.mono (g := fun i => (j i).val) fun i => (j i).isLt.le)
  simp only [IntData.shift, sum_filter]
  refine ((h.centre hj').imul h.scale).isub (sum_program hk hs ?_)
  intro J Y σ he u hu
  have h' := h.pull he
  have hu' := (hoff.pull he).nadd hu.finVal
  have he' := (fin_entry (hx.pull he) hu).imul h'.scale
  have ht := (he'.isub (h'.centre hu')).imul (h'.mu hu' (hj'.pull he) (hs'.pull he))
  have hc : P Y (fun t => decide (j (σ t) < u t)) := (hj.finVal.pull he).nlt hu.finVal
  exact hc.ite ht (P.const Y (0 : ℤ))

theorem Data.distance (h : Data X E) (hk : P X k) (hs : Small X k) (hx : P X x) :
    P X (fun i => (E i).distance (x i)) := by
  unfold IntData.distance
  refine sum_program hk hs ?_
  intro J Y σ he u hu
  have h' := h.pull he
  have hu' := ((h.rank.nsub hk).pull he).nadd hu.finVal
  have hs' := ((h.small.sub k).pull he).add
    ((hs.pull he).mono (g := fun i => (u i).val) fun i => (u i).isLt.le)
  have hz := (fin_entry (hx.pull he) hu).imul (int_power h'.scale 2)
  exact (h'.diagonal hu' hs').imul
    (int_power (hz.isub (h'.shift (hk.pull he) (hs.pull he) hu (hx.pull he))) 2)

theorem Data.width (h : Data X E) (hk : P X k) (hs : Small X k) (hx : P X x) :
    P X (fun i => (E i).width (x i)) := by
  have hr := (scaled_int h.scale h.radius h.denom).imul (int_power h.scale 4)
  exact (hr.isub (h.distance hk hs hx)).imul
    (h.reciprocal (h.rank.nsub hk.succ) (h.small.sub _))

theorem interval_program (hs : P X s) (ht : P X t)
    (hb : Small X (fun i => (Icc (s i) (t i)).card)) :
    P X (fun i => intervalList (s i) (t i)) := by
  have hn := ((ht.iadd (P.const X 1)).isub hs).itoNat
  unfold intervalList
  refine hn.tabulate (hb.congr fun _ => Int.card_Icc _ _) ?_
  intro J Y σ he n _ hp
  exact (hs.pull he).iadd hp.intCast

theorem cleared_program (ht : P X t) (hz : P X z) (hn : P X N) (hq : P X Q)
    (hb : Small X (fun i => (clearedInterval (t i) (z i) (N i) (Q i)).card)) :
    P X (fun i => clearedList (t i) (z i) (N i) (Q i)) := by
  have hw := (((hz.natAbs.npow_const 2).nmul hn).ndiv hq).nsqrt.intCast
  exact interval_program ((hw.isub ht).idiv hz).ineg ((hw.iadd ht).idiv hz) hb

theorem Data.branch (h : Data X E) (hk : P X k) (hs : Small X k)
    (hx : P X x) (hb : Small X (fun i => ((E i).branch (x i)).card)) :
    P X (fun i => branchList (E i) (x i)) := by
  have hzero : P X (fun i => (0 : Fin (k i + 1))) := P.const X (0 : ℕ)
  have ht := h.shift hk.succ hs.succ hzero (child_program (P.const X (0 : ℤ)) hx)
  exact cleared_program ht (int_power h.scale 2) (h.width hk hs hx).itoNat
    (h.scale.natAbs.npow_const 6) hb

theorem Data.children_program (h : Data X E) (hk : P X k) (hs : Small X k)
    (hx : P X x) (hb : Small X (fun i => ((E i).branch (x i)).card)) :
    P X (fun i => children (E i) (x i)) := by
  unfold children
  refine (h.branch hk hs hx hb).map ?_
  intro J Y σ he z _ hz
  exact child_program hz (hx.pull he)

end ECSolve.Integral.Ellipsoid
