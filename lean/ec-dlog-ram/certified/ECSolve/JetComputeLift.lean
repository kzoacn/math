import ECSolve.JetComputeTheta
import ECSolve.JetComputeJacobian
import ECSolve.JetLiftCost

/-!
# Binary program for the common three-variable lift

The state of the outer loop is exactly three coefficient lists. The
state width is bounded using their length bounds. The correction vector
is formed by the finite row computation and three scalar solves.
-/

namespace ECSolve.Jet

open TraceCRT.BinaryPT Chart

def Block.image {L : Type*} {K : ℕ} (p : Block L K) :=
  ((p.reg 0).val,(p.reg 1).val,(p.reg 2).val)

variable {I J : Type} {X : I → Tree} {Y : J → Tree} {σ : J → I}
    {L : I → Type} [∀ i, Pack (L i)] {k n : I → ℕ}

def PB (X : I → Tree) (p : ∀ i, Block (L i) (k i)) : Prop :=
  P X (fun i => (p i).image)

namespace PB

variable {p : ∀ i, Block (L i) (k i)}
    {b : ∀ i, Triple (Cell (L i) (k i))}

theorem pull (hp : PB X p) (hs : Sub X Y σ) : PB Y (fun j => p (σ j)) :=
  P.pull hp hs

theorem image (hp : PB X p) : P X (fun i => (p i).image) := hp

theorem reg (hp : PB X p) (a : Fin 3) : PC X (fun i => (p i).reg a) := by
  fin_cases a
  · exact hp.image.fst
  · exact hp.image.snd.fst
  · exact hp.image.snd.snd

theorem pack (hb : ∀ a, PC X (fun i => b i a)) (c : I → ℕ) :
    PB X (fun i => Block.pack (b i) (c i)) := by
  simp only [PB,Block.image,Block.reg_pack]
  exact (hb 0).reg.val.pair ((hb 1).reg.val.pair (hb 2).reg.val)

variable [∀ i, Field (L i)] {x : ∀ i, L i}

theorem loop (hL : PField X L) (sk : Small X k) (hn : P X n) (sn : Small X n)
    (f : ∀ i, ℕ → Block (L i) (k i)) (h0 : PB X (fun i => f i 0))
    (step : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → ℕ}, (∀ t, j t < n (σ t)) → P Y j →
        PB Y (fun t => f (σ t) (j t)) → PB Y (fun t => f (σ t) (j t+1))) :
    PB X (fun i => f i (n i)) := by
  have h := hL.bounded.list sk.succ
  obtain ⟨d,hd⟩ := h.prod (h.prod h)
  refine hn.loop (A := fun i _ => List (L i) × List (L i) × List (L i)) sn
    (fun i j => (f i j).image) ⟨d,?_⟩ h0 step
  intro i j _
  exact hd i (⟨_,((f i j).reg 0).small⟩,⟨_,((f i j).reg 1).small⟩,
    ⟨_,((f i j).reg 2).small⟩)

theorem start (hL : PField X L) (k : I → ℕ) (hx : P X x) :
    PB X (fun t => Block.start (k t) (x t)) := by
  unfold Block.start
  apply pack
  intro a
  fin_cases a
  · exact PC.lit k hx
  · exact PC.lit k hL.one
  · exact PC.lit k hL.zero

theorem residual (hp : PB X p) (hL : PField X L) (hk : P X k) (sk : Small X k)
    {v : ∀ i, Cell (L i) (k i)} (hv : PC X v) (j : ℕ) :
    PC X (fun i => Block.residual (v i) j (p i)) := by
  have hu := hp.reg 0
  have ht := hp.reg 2
  have hg := (hp.reg 1).pow hL hk sk (P.const X (j^2-1)) (Small.const X _)
  have hw := hu.pow hL hk sk (P.const X (j*(j-1)/2)) (Small.const X _)
  have hl := (hg.mul hL hk hw).mul hL hk
    (ht.theta hL hk sk (hu.pow hL hk sk (P.const X j) (Small.const X _)))
  have hr := hv.mul hL hk ((ht.theta hL hk sk hu).pow hL hk sk
    (P.const X (j^2:ℕ)) (Small.const X _))
  exact (hl.sub hL hr).tick

theorem row (hp : PB X p) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hb : ∀ a, PC X (fun i => b i a)) (hn : P X n) (a : Fin 3) :
    P X (fun i => (Block.row (b i) (p i) (n i)).val a) := by
  simp only [Block.row_val]
  exact hL.neg ((hp.residual hL hk sk (hb a) (a.val+2)).read hL hn)

theorem correct (hp : PB X p) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hx : P X x) (hn : P X n) (sn : Small X n) {v : ∀ i, Triple (L i)}
    (hv : ∀ a, P X (fun i => v i a)) (a : Fin 3) :
    PC X (fun i => Block.correct (x i) (p i) (n i) (v i) a) := by
  have hd := Scalar.compute_solve hL hx hv a
  exact (hp.reg a).add hL (PC.monomial hL hk sk hn sn hd)

theorem advance (hp : PB X p) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hx : P X x) (hb : ∀ a, PC X (fun i => b i a)) (hn : P X n) (sn : Small X n) :
    PB X (fun i => Block.advance (x i) (b i) (p i) (n i)) := by
  simp only [Block.advance]
  apply pack
  exact hp.correct hL hk sk hx hn.succ sn.succ (hp.row hL hk sk hb hn.succ)

theorem stage (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hx : P X x) (hb : ∀ a, PC X (fun i => b i a)) (hn : P X n) (sn : Small X n) :
    PB X (fun i => Block.stage (x i) (b i) (n i)) := by
  refine loop hL sk hn sn (fun i => Block.stage (x i) (b i)) ?_ ?_
  · simp only [Block.stage]
    exact start hL k hx
  · intro J Y σ hs j hj hjp hp
    simp only [Block.stage]
    exact hp.advance (hL.pull hs) (hk.pull hs) (sk.pull hs) (hx.pull hs)
      (fun a => (hb a).pull hs) hjp ((sn.pull hs).mono fun i => (hj i).le)

end PB

namespace PI

variable {ι : I → Type} [∀ i, Pack (ι i)] [∀ i, Field (L i)]
    {A : ∀ i, Input (ι i) (L i)} {x : ∀ i, L i}

theorem entries (ha : PI X A) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (j : Fin 3) : PC X (fun i => (A i).entries (k i) j) := by
  have hu := PC.load hk ha.a
  have hr := PC.load hk ha.r
  have hs := PC.load hk ha.s
  fin_cases j
  · exact hu
  · exact hs.mul hL hk (hu.pow hL hk sk (P.const X 2) (Small.const X 2))
  · exact (hu.pow hL hk sk (P.const X 4) (Small.const X 4)).mul hL hk
      ((hr.mul hL hk hs).sub hL hu)

theorem main (ha : PI X A) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hx : P X x) : PB X (fun i => (A i).main (k i) (x i)) :=
  PB.stage hL hk sk hx (ha.entries hL hk sk) hk sk

end PI
end ECSolve.Jet
