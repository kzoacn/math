import ECSolve.PrimaryField
import ECSolve.Pointwise

/-!
# Uniform programs for the individual operations of the net ladder

A chart is supplied as five field elements. An integer index is supplied
in the order used by the ladder, with the second-axis coefficient first.
The coefficient field may vary with the input.
-/

namespace ECSolve.Columns.Bits
open ECSolve.TraceCRT.BinaryPT ECSolve.Grid

variable {I : Type} {X : I → Tree}

section Logic

variable {a b : I → Prop} [∀ i, Decidable (a i)] [∀ i, Decidable (b i)]

theorem test_and (ha : P X (fun i => decide (a i))) (hb : P X (fun i => decide (b i))) :
    P X (fun i => decide (a i ∧ b i)) :=
  (ha.band hb).congr fun i => by simp

theorem test_or (ha : P X (fun i => decide (a i))) (hb : P X (fun i => decide (b i))) :
    P X (fun i => decide (a i ∨ b i)) :=
  (ha.bor hb).congr fun i => by simp

theorem test_not (ha : P X (fun i => decide (a i))) :
    P X (fun i => decide (¬a i)) :=
  ha.bnot.congr fun i => by simp

end Logic

section Indices
variable {p : I → Idx}

theorem small (hp : P X p) : P X (fun i => Grid.small (p i)) := by
  have hl := test_and (hp.fst.eq (P.const X (0 : ℤ)))
    (test_and ((P.const X (-4 : ℤ)).ile hp.snd) (hp.snd.ile (P.const X (4 : ℤ))))
  have hr := test_and (test_or (hp.fst.eq (P.const X (1 : ℤ)))
    (hp.fst.eq (P.const X (-1 : ℤ))))
    (test_and ((P.const X (-2 : ℤ)).ile hp.snd) (hp.snd.ile (P.const X (2 : ℤ))))
  exact test_or hl hr

theorem left (hp : P X p) : P X (fun i => Grid.left (p i)) := by
  have h0 := P.const X (0 : ℤ)
  have h1 := P.const X (1 : ℤ)
  have h2 := P.const X (2 : ℤ)
  have hi := (hp.fst.iadd h1).idiv h2
  have hj := hp.fst.idiv h2
  have hk := hp.snd.idiv h2
  have hs := test_or (test_and (hp.fst.ilt h0) (h0.ile hp.snd))
    (test_and (h0.ile hp.fst) (hp.snd.ilt h0))
  exact hi.pair ((hi.eq hj).ite (hk.iadd h1) (hs.ite ((hp.snd.iadd h1).idiv h2) hk))

theorem right (hp : P X p) : P X (fun i => Grid.right (p i)) :=
  (hp.fst.isub (left hp).fst).pair (hp.snd.isub (left hp).snd)

theorem pivot (hp : P X p) : P X (fun i => Grid.pivot (p i)) :=
  ((left hp).fst.isub (right hp).fst).pair ((left hp).snd.isub (right hp).snd)

theorem center (hp : P X p) : P X (fun i => Grid.center (p i)) :=
  (hp.fst.idiv (P.const X (2 : ℤ))).pair (hp.snd.idiv (P.const X (2 : ℤ)))

theorem up (hp : P X p) : P X (fun i => Grid.up (p i)) :=
  hp.fst.pair (hp.snd.iadd (P.const X (1 : ℤ)))

theorem down (hp : P X p) : P X (fun i => Grid.down (p i)) :=
  hp.fst.pair (hp.snd.isub (P.const X (1 : ℤ)))

theorem depth (hp : P X p) : P X (fun i => Grid.depth (p i)) :=
  (hp.fst.natAbs.nmax hp.snd.natAbs).clog_two

theorem depth_small (hp : P X p) : Small X (fun i => Grid.depth (p i)) :=
  (hp.fst.natAbs.nmax hp.snd.natAbs).small_clog_two

end Indices

def source {K : Type*} [Field K] (C : Chart.Input K) := (C.a,C.r,C.s,C.x,C.y)

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    {C : ∀ i, Chart.Input (K i)}
    (hK : PField X K) (hC : P X (fun i => source (C i)))
    {k : I → ℤ} {p : I → Idx} {f : ∀ i, Idx → K i}

include hK hC

theorem rowZero (hk : P X k) : P X (fun i => (C i).rowZero (k i)) := by
  have ha := hC.fst
  have hr := hC.snd.fst
  have hs := hC.snd.snd.fst
  have h3 := hK.mul hs (hK.pow ha (P.const X 2))
  have h4 := hK.mul (hK.pow ha (P.const X 4)) (hK.sub (hK.mul hr hs) ha)
  exact (hk.eq (P.const X (1 : ℤ))).ite hK.one ((hk.eq (P.const X (2 : ℤ))).ite ha
    ((hk.eq (P.const X (3 : ℤ))).ite h3 ((hk.eq (P.const X (4 : ℤ))).ite h4 hK.zero)))

theorem rowOne (hk : P X k) : P X (fun i => (C i).rowOne (k i)) := by
  have ha := hC.fst
  have hr := hC.snd.fst
  have hx := hC.snd.snd.snd.fst
  have hy := hC.snd.snd.snd.snd
  have h₁ := hK.mul ha (hK.sub (hK.sub (hK.neg hy) (hK.mul hr hx)) ha)
  have h₂ := hK.div (hK.mul ha hy) (hK.pow hx (P.const X 2))
  exact (hk.eq (P.const X (-2 : ℤ))).ite h₁ ((hk.eq (P.const X (-1 : ℤ))).ite
    (hK.neg hx) ((hk.eq (P.const X (2 : ℤ))).ite h₂ hK.one))

theorem seed (hp : P X p) : P X (fun i => (C i).seed (p i)) := by
  have hz := (hp.snd.ilt (P.const X (0 : ℤ))).ite (hK.neg (rowZero hK hC hp.snd.ineg))
    (rowZero hK hC hp.snd)
  have ho := (hp.fst.eq (P.const X (1 : ℤ))).ite (rowOne hK hC hp.snd)
    (hK.neg (rowOne hK hC hp.snd.ineg))
  exact (hp.fst.eq (P.const X (0 : ℤ))).ite hz ho

theorem seedFn : PF X (fun i => (C i).seed) :=
  fun {_ _ _} h {_} hp => seed (hK.pull h) (hC.pull h) hp

theorem combine (hf : PF X f) (hp : P X p) :
    P X (fun i => (C i).combine (f i) (p i)) := by
  have hu := left hp
  have hv := right hp
  have h₁ := hK.mul (hK.mul (hf.apply (up hu)) (hf.apply (down hu)))
    (hK.pow (hf.apply hv) (P.const X 2))
  have h₂ := hK.mul (hK.mul (hf.apply (up hv)) (hf.apply (down hv)))
    (hK.pow (hf.apply hu) (P.const X 2))
  exact hK.div (hK.sub h₁ h₂) (seed hK hC (pivot hp))

theorem update (hf : PF X f) (hp : P X p) :
    P X (fun i => (C i).rule.update (f i) (p i)) :=
  (small hp).bite (seed hK hC hp) (combine hK hC hf hp)

theorem updateFn (hf : PF X f) : PF X (fun i => (C i).rule.update (f i)) :=
  fun {_ _ _} h {_} hp => update (hK.pull h) (hC.pull h) (hf.pull h) hp

end ECSolve.Columns.Bits
