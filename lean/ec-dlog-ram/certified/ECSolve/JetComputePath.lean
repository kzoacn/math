import ECSolve.JetComputeLift
import ECSolve.JetBases

/-!
# Marked parameters and normalized bases in the binary model

A family of columns is accessed by index. Each request touches at most
two marked coordinates. The branch order must also be computable.
-/

namespace ECSolve.Jet

open TraceCRT.BinaryPT

variable {I J : Type} {X : I → Tree} {Y : J → Tree} {σ : J → I}
    {L : I → Type} [∀ i, Pack (L i)] {k a : I → ℕ}
    {ι κ : I → Type} [∀ i, Pack (ι i)] [∀ i, Pack (κ i)]

theorem PC.ite {s : I → Prop} [∀ i, Decidable (s i)]
    {x y : ∀ i, Cell (L i) (k i)} (hs : P X (fun i => decide (s i)))
    (hx : PC X x) (hy : PC X y) :
    PC X (fun i => if s i then x i else y i) := by
  refine (hs.ite hx.val hy.val).congr ?_
  intro i
  by_cases h : s i <;> simp [h]

/-- Pointwise computation on a varying finite index type. -/
structure Lookup (X : I → Tree) (f : ∀ i, ι i → Cell (L i) (k i)) : Prop where
  get : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
    ∀ {u : ∀ j, ι (σ j)}, P Y u → PC Y (fun j => f (σ j) (u j))

namespace Lookup

variable {f : ∀ i, ι i → Cell (L i) (k i)} {g : ∀ i, κ i → Cell (L i) (k i)}

theorem apply (hf : Lookup X f) {u : ∀ i, ι i} (hu : P X u) :
    PC X (fun i => f i (u i)) :=
  hf.get (.self X) hu

theorem sum (hf : Lookup X f) (hg : Lookup X g) :
    Lookup X (fun i => Sum.elim (f i) (g i)) := by
  constructor
  intro J Y σ hs u hu
  unfold PC
  apply hu.sumCases
  · intro R Z τ ht x he hx
    exact (hf.get (hs.trans ht) hx).val.congr fun j => by dsimp only; rw [he j]; rfl
  · intro R Z τ ht x he hx
    exact (hg.get (hs.trans ht) hx).val.congr fun j => by dsimp only; rw [he j]; rfl

theorem inverse [∀ i, Field (L i)] (hf : Lookup X f)
    (hL : PField X L) (hk : P X k) (sk : Small X k) :
    Lookup X (fun i j => (f i j).inverse) :=
  ⟨fun {_ _ _} hs {_} hu =>
    (hf.get hs hu).inverse (hL.pull hs) (hk.pull hs) (sk.pull hs)⟩

end Lookup

variable [∀ i, Field (L i)] {p : ∀ i, Block (L i) (k i)}
    {A : ∀ i, Input (ι i) (L i)} {z : ∀ i, ι i → L i} {c : ∀ i, Fin (a i) → L i}

namespace PB

theorem lam (hp : PB X p) (hL : PField X L) (hk : P X k) (sk : Small X k) :
    PC X (fun i => (p i).lam) :=
  (hp.reg 2).lambda hL hk sk

theorem gamma (hp : PB X p) (hL : PField X L) (hk : P X k) (sk : Small X k) :
    PC X (fun i => (p i).gamma) :=
  (hp.reg 1).mul hL hk ((hp.lam hL hk sk).inverse hL hk sk)

theorem home (hp : PB X p) (hL : PField X L) (hk : P X k) (sk : Small X k) :
    PC X (fun i => (p i).home) := by
  have hu := hp.reg 0
  have hd := ((PC.lit k hL.one).sub hL hu).inverse hL hk sk
  exact ((hd.pow hL hk sk (P.const X 2) (Small.const X 2)).mul hL hk hu).add hL
    ((hp.reg 2).tail hL hk sk hu)

theorem target (hp : PB X p) (hL : PField X L) (hk : P X k) (sk : Small X k)
    {v : ∀ i, List (L i)} (hv : P X v) :
    PC X (fun i => (p i).target (v i)) :=
  (hp.home hL hk sk).add hL
    ((((hp.gamma hL hk sk).inverse hL hk sk).pow hL hk sk (P.const X 2)
      (Small.const X 2)).mul hL hk (PC.load hk hv))

theorem arg (hp : PB X p) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (ha : PI X A) (hz : PF X z) :
    Lookup X (fun i => (p i).arg (A i) (z i)) := by
  constructor
  intro J Y σ hs u hu
  have hr := (hp.pull hs).target (hL.pull hs) (hk.pull hs) (sk.pull hs) (ha.ξ hs hu)
  exact ((hp.reg 2).pull hs).parameter (hL.pull hs) (hk.pull hs) (sk.pull hs) hr (hz hs hu)

theorem single (hp : PB X p) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (ha : PI X A) (hz : PF X z) :
    Lookup X (fun i => (p i).single (A i) (z i)) := by
  constructor
  intro J Y σ hs u hu
  exact ((hp.reg 2).pull hs).theta (hL.pull hs) (hk.pull hs) (sk.pull hs)
    ((hp.arg hL hk sk ha hz).get hs hu)

theorem scalar (hp : PB X p) (hL : PField X L) (hk : P X k) (sk : Small X k) :
    Lookup X (fun i (j : Fin 3) =>
      if j.val = 0 then Cell.lit (k i) (-1:L i)
      else if j.val = 1 then (p i).reg 1 else (p i).lam) := by
  constructor
  intro J Y σ hs u hu
  have hv := hu.finVal
  exact PC.ite (hv.eq (P.const Y 0))
    (PC.lit _ ((hL.neg hL.one).pull hs)) (PC.ite (hv.eq (P.const Y 1))
      ((hp.reg 1).pull hs) ((hp.lam hL hk sk).pull hs))

variable [∀ i, LinearOrder (ι i)]

theorem pair (hp : PB X p) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (ha : PI X A) (hz : PF X z) (hl : PF₂ X (fun i (u v : ι i) => decide (u < v))) :
    Lookup X (fun i (j : ι i × ι i) => (p i).pair (A i) (z i) j.1 j.2) := by
  constructor
  intro J Y σ hs u hu
  have hq := hp.arg hL hk sk ha hz
  have hm := (hq.get hs hu.fst).mul (hL.pull hs) (hk.pull hs) (hq.get hs hu.snd)
  have ht := ((hp.reg 2).pull hs).theta (hL.pull hs) (hk.pull hs) (sk.pull hs) hm
  exact PC.ite (hl hs hu.fst hu.snd) ht (PC.lit _ (hL.one.pull hs))

theorem tag (hp : PB X p) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (ha : PI X A) (hz : PF X z) (hl : PF₂ X (fun i (u v : ι i) => decide (u < v)))
    (hc : PF X c) :
    Lookup X (fun i => (p i).tag (A i) (z i) (c i)) := by
  have he : Lookup X (fun i j => Cell.lit (k i) (c i j)) :=
    ⟨fun {_ _ _} hs {_} hu => PC.lit _ (hc hs hu)⟩
  exact (hp.scalar hL hk sk).sum ((hp.arg hL hk sk ha hz).sum
    ((hp.single hL hk sk ha hz).sum ((hp.pair hL hk sk ha hz hl).sum he)))

theorem slot (hp : PB X p) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (ha : PI X A) (hz : PF X z) (hl : PF₂ X (fun i (u v : ι i) => decide (u < v)))
    (hc : PF X c) :
    Lookup X (fun i => (p i).slot (A i) (z i) (c i)) := by
  have ht : Lookup X (fun i (_ : Unit) => (p i).reg 2) :=
    ⟨fun {_ _ _} hs {_} _ => (hp.reg 2).pull hs⟩
  have hu := hp.tag hL hk sk ha hz hl hc
  exact ht.sum (hu.sum (hu.inverse hL hk sk))

end PB

theorem PC.guard {x : ∀ i, Cell (L i) (k i)} (hx : PC X x)
    (hL : PField X L) (hk : P X k) (sk : Small X k) :
    P X (fun i => (x i).guard.val) :=
  hL.denseCellAdd hx.val ((hk.succ.replicate sk.succ hL.zero).append hL.one.singleton)

namespace PI

variable [∀ i, LinearOrder (ι i)] {o : ∀ i, ι i}

theorem slot (ha : PI X A) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (ho : P X o) (hz : PF X z) (hl : PF₂ X (fun i (u v : ι i) => decide (u < v)))
    (hc : PF X c) :
    Lookup X (fun i => (A i).slot (z i) (o i) (c i) (k i)) := by
  have hp := ha.main hL hk sk (hz (.self X) ho)
  constructor
  intro J Y σ hs u hu
  exact (hp.slot hL hk sk ha hz hl hc).get hs hu

theorem guarded (ha : PI X A) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (ho : P X o) (hz : PF X z) (hl : PF₂ X (fun i (u v : ι i) => decide (u < v)))
    (hc : PF X c) :
    PF X (fun i j => ((A i).guarded (z i) (o i) (c i) (k i) j).val) := by
  intro J Y σ hs u hu
  exact ((ha.slot hL hk sk ho hz hl hc).get hs hu).guard (hL.pull hs) (hk.pull hs) (sk.pull hs)

end PI
end ECSolve.Jet
