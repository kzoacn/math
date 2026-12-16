import ECSolve.ProjectArithmetic
import ECSolve.JetInput
import ECSolve.JetTheta

/-!
# Uniform binary programs for dense jets

Only the coefficient list of a jet is stored in the binary language.
All counters are external to this representation. Every jet loop has
a uniform bound on each intermediate list, independent of the field
values and of the preceding iterations.
-/

namespace ECSolve.Jet

open TraceCRT.BinaryPT

variable {I J : Type} {X : I → Tree} {Y : J → Tree} {σ : J → I}
    {L : I → Type} [∀ i, Pack (L i)] {k n : I → ℕ}

structure PI {ι : I → Type} [∀ i, Pack (ι i)] (X : I → Tree)
    (A : ∀ i, Input (ι i) (L i)) : Prop where
  a : P X (fun i => (A i).a)
  r : P X (fun i => (A i).r)
  s : P X (fun i => (A i).s)
  ξ : PF X (fun i => (A i).ξ)

theorem PI.pull {ι : I → Type} [∀ i, Pack (ι i)] {A : ∀ i, Input (ι i) (L i)}
    (h : PI X A) (hs : Sub X Y σ) : PI Y (fun j => A (σ j)) :=
  ⟨h.a.pull hs,h.r.pull hs,h.s.pull hs,fun {_ _ _} ht {_} hu => h.ξ (hs.trans ht) hu⟩

def PC (X : I → Tree) (x : ∀ i, Cell (L i) (k i)) : Prop :=
  P X (fun i => (x i).val)

namespace PC

variable {x y : ∀ i, Cell (L i) (k i)}

theorem pull (hx : PC X x) (hs : Sub X Y σ) : PC Y (fun j => x (σ j)) :=
  P.pull hx hs

theorem val (hx : PC X x) : P X (fun i => (x i).val) := hx

theorem reg (hx : PC X x) : PC X (fun i => (x i).reg) := hx

theorem charge (hx : PC X x) (c : I → ℕ) : PC X (fun i => (x i).charge (c i)) := hx

theorem tick (hx : PC X x) : PC X (fun i => (x i).tick) := hx

theorem lit (k : I → ℕ) {a : ∀ i, L i} (ha : P X a) :
    PC X (fun i => Cell.lit (k i) (a i)) :=
  ha.singleton

theorem load {p : ∀ i, List (L i)} (hk : P X k) (hp : P X p) :
    PC X (fun i => Cell.load (k i) (p i)) :=
  hp.denseKeep hk.succ

variable [∀ i, Field (L i)]

theorem add (hx : PC X x) (hL : PField X L) (hy : PC X y) :
    PC X (fun i => (x i).add (y i)) :=
  hL.denseCellAdd hx.val hy.val

theorem sub (hx : PC X x) (hL : PField X L) (hy : PC X y) :
    PC X (fun i => (x i).sub (y i)) :=
  hL.denseSub hx.val hy.val

theorem mul (hx : PC X x) (hL : PField X L) (hk : P X k) (hy : PC X y) :
    PC X (fun i => (x i).mul (y i)) :=
  (hL.denseCellMul hx.val hy.val).denseKeep hk.succ

theorem read (hx : PC X x) (hL : PField X L) (hn : P X n) :
    P X (fun i => ((x i).read (n i)).val) :=
  hL.denseRead hx.val hn

theorem loop (hL : PField X L) (sk : Small X k) (hn : P X n) (sn : Small X n)
    (f : ∀ i, ℕ → Cell (L i) (k i)) (h0 : PC X (fun i => f i 0))
    (step : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → ℕ}, (∀ t, j t < n (σ t)) → P Y j →
        PC Y (fun t => f (σ t) (j t)) → PC Y (fun t => f (σ t) (j t+1))) :
    PC X (fun i => f i (n i)) := by
  obtain ⟨d,hd⟩ := hL.bounded.list sk.succ
  exact hn.loop (A := fun i _ => List (L i)) sn (fun i j => (f i j).val)
    ⟨d,fun i j _ => hd i ⟨_,(f i j).small⟩⟩ h0 step

theorem pow (hx : PC X x) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hn : P X n) (sn : Small X n) : PC X (fun i => (x i).pow (n i)) := by
  refine loop hL sk hn sn (fun i => (x i).pow) ?_ ?_
  · simp only [Cell.pow]
    exact lit k hL.one
  · intro J Y σ hs j _ _ hp
    simp only [Cell.pow]
    exact hp.mul (hL.pull hs) (hk.pull hs) (hx.pull hs)

theorem geometric (hx : PC X x) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hn : P X n) (sn : Small X n) : PC X (fun i => (x i).geometric (n i)) := by
  refine loop hL sk hn sn (fun i => (x i).geometric) ?_ ?_
  · simp only [Cell.geometric]
    exact lit k hL.one
  · intro J Y σ hs j _ _ hp
    simp only [Cell.geometric]
    have hF := hL.pull hs
    exact (lit _ hF.one).add hF (hp.mul hF (hk.pull hs) (hx.pull hs))

theorem inverse (hx : PC X x) (hL : PField X L) (hk : P X k) (sk : Small X k) :
    PC X (fun i => (x i).inverse) := by
  have hb := lit k (hL.inv (hx.reg.read hL (P.const X 0)))
  have hw := (lit k hL.one).sub hL (hx.reg.mul hL hk hb)
  exact (hw.geometric hL hk sk hk sk).mul hL hk hb

theorem monomial {u : ∀ i, L i} (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hn : P X n) (sn : Small X n) (hu : P X u) :
    PC X (fun i => Cell.monomial (k i) (n i) (u i)) :=
  ((load hk (hL.zero.cons hL.one.singleton)).pow hL hk sk hn sn).mul hL hk (lit k hu)

end PC

theorem compute_inv [∀ i, Field (L i)] {p : ∀ i, List (L i)}
    (hL : PField X L) (hk : P X k) (sk : Small X k) (hp : P X p) :
    P X (fun i => (inv (k i) (p i)).val) :=
  ((PC.load hk hp).inverse hL hk sk).val

end ECSolve.Jet
