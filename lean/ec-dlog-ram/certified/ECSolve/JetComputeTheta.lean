import ECSolve.JetCompute
import ECSolve.JetParameter

/-!
# Binary programs for theta windows and a single parameter lift

All powers appearing here have polynomially bounded exponents in the
precision. The two loops for the Tate tail share the parameter and
the reciprocal computed before either loop.
-/

namespace ECSolve.Jet.PC

open TraceCRT.BinaryPT

variable {I : Type} {X : I → Tree} {L : I → Type} [∀ i, Pack (L i)] [∀ i, Field (L i)]
    {k m n : I → ℕ} {x y v : ∀ i, Cell (L i) (k i)} {u : ∀ i, L i}

theorem numeral (hL : PField X L) (sk : Small X k) (hn : P X n) (sn : Small X n) :
    PC X (fun i => Cell.numeral (L i) (k i) (n i)) := by
  refine loop hL sk hn sn (fun i => Cell.numeral (L i) (k i)) ?_ ?_
  · simp only [Cell.numeral]
    exact lit k hL.zero
  · intro J Y σ hs j _ _ hp
    simp only [Cell.numeral]
    exact hp.add (hL.pull hs) (lit _ (hL.one.pull hs))

theorem total (hL : PField X L) (sk : Small X k) (hn : P X n) (sn : Small X n)
    (f : ∀ i, ℕ → Cell (L i) (k i))
    (body : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
      ∀ {j : J → ℕ}, P Y j → Small Y j → PC Y (fun t => f (σ t) (j t))) :
    PC X (fun i => Cell.total (f i) (n i)) := by
  refine loop hL sk hn sn (fun i => Cell.total (f i)) ?_ ?_
  · simp only [Cell.total]
    exact lit k hL.zero
  · intro J Y σ hs j hj hjp hp
    simp only [Cell.total]
    exact hp.add (hL.pull hs) (body hs hjp ((sn.pull hs).mono fun t => (hj t).le))

theorem weight (hx : PC X x) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hn : P X n) (sn : Small X n) : PC X (fun i => (x i).weight (n i)) := by
  have ha := (lit k (hL.neg hL.one)).pow hL hk sk hn sn
  have hb := hx.pow hL hk sk ((hn.nmul hn.succ).ndiv (P.const X 2))
    ((sn.mul sn.succ).div (fun _ => 2))
  exact (ha.mul hL hk hb).tick

theorem thetaTerm (hx : PC X x) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hy : PC X y) (hv : PC X v) (hn : P X n) (sn : Small X n) :
    PC X (fun i => Cell.thetaTerm (x i) (y i) (v i) (n i)) :=
  ((hx.weight hL hk sk hn sn).mul hL hk
    ((hv.pow hL hk sk hn sn).sub hL (hy.pow hL hk sk hn.succ sn.succ))).tick

theorem theta (hx : PC X x) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hy : PC X y) : PC X (fun i => (x i).theta (y i)) := by
  have hv := hy.reg.inverse hL hk sk
  refine total hL sk hk.succ sk.succ
    (fun i => Cell.thetaTerm (x i).reg (y i).reg (y i).reg.inverse.reg) ?_
  intro J Y σ hs j hj sj
  exact (hx.reg.pull hs).thetaTerm (hL.pull hs) (hk.pull hs) (sk.pull hs)
    (hy.reg.pull hs) (hv.reg.pull hs) hj sj

theorem jacobiTerm (hx : PC X x) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hn : P X n) (sn : Small X n) : PC X (fun i => (x i).jacobiTerm (n i)) :=
  ((hx.weight hL hk sk hn sn).mul hL hk
    (numeral hL sk ((P.const X 2).nmul hn).succ ((Small.const X 2).mul sn).succ)).tick

theorem lambda (hx : PC X x) (hL : PField X L) (hk : P X k) (sk : Small X k) :
    PC X (fun i => (x i).lambda) := by
  refine total hL sk hk.succ sk.succ (fun i => (x i).reg.jacobiTerm) ?_
  intro J Y σ hs j hj sj
  exact (hx.reg.pull hs).jacobiTerm (hL.pull hs) (hk.pull hs) (sk.pull hs) hj sj

theorem tailTerm (hx : PC X x) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hy : PC X y) (hv : PC X v) (hm : P X m) (sm : Small X m)
    (hn : P X n) (sn : Small X n) :
    PC X (fun i => Cell.tailTerm (x i) (y i) (v i) (m i) (n i)) := by
  have ha := (numeral hL sk hn sn).mul hL hk
    (hx.pow hL hk sk (hm.succ.nmul hn) (sm.succ.mul sn))
  have hb := ((hy.pow hL hk sk hn sn).add hL (hv.pow hL hk sk hn sn)).sub hL
    (numeral hL sk (P.const X 2) (Small.const X 2))
  exact (ha.mul hL hk hb).tick

theorem tail (hx : PC X x) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hy : PC X y) : PC X (fun i => (x i).tail (y i)) := by
  have hv := hy.reg.inverse hL hk sk
  refine total hL sk hk sk (fun i a =>
    (Cell.total (Cell.tailTerm (x i).reg (y i).reg (y i).reg.inverse.reg a) (k i+1)).tick) ?_
  intro J Y σ hs a ha sa
  apply PC.tick
  refine total (hL.pull hs) (sk.pull hs) (hk.succ.pull hs) (sk.succ.pull hs)
    (fun i => Cell.tailTerm (x (σ i)).reg (y (σ i)).reg (y (σ i)).reg.inverse.reg (a i)) ?_
  intro J' Y' τ ht j hj sj
  have h := hs.trans ht
  exact (hx.reg.pull h).tailTerm (hL.pull h) (hk.pull h) (sk.pull h)
    (hy.reg.pull h) (hv.reg.pull h) (ha.pull ht) (sa.pull ht) hj sj

theorem discrepancy (hx : PC X x) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hy : PC X y) (hv : PC X v) :
    PC X (fun i => Cell.discrepancy (x i) (y i) (v i)) :=
  hv.sub hL ((((lit k hL.one).sub hL hv).pow hL hk sk (P.const X 2)
    (Small.const X 2)).mul hL hk (hy.sub hL (hx.tail hL hk sk hv)))

theorem argStep (hx : PC X x) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hy : PC X y) (hu : P X u) (hv : PC X v) (hn : P X n) (sn : Small X n) :
    PC X (fun i => Cell.argStep (x i) (y i) (u i) (v i) (n i)) := by
  have hr := (hx.discrepancy hL hk sk hy hv.reg).read hL hn
  have ha := hy.read hL (P.const X 0)
  have htwo : P X (fun i => (2:L i)) := (hL.add hL.one hL.one).congr
    fun _ => one_add_one_eq_two
  have hd := hL.div (hL.neg hr) (hL.add hL.one (hL.mul
    (hL.mul htwo (hL.sub hL.one hu)) ha))
  exact hv.add hL (monomial hL hk sk hn sn hd)

theorem argStage (hx : PC X x) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hy : PC X y) (hu : P X u) (hn : P X n) (sn : Small X n) :
    PC X (fun i => Cell.argStage (x i) (y i) (u i) (n i)) := by
  refine loop hL sk hn sn (fun i => Cell.argStage (x i) (y i) (u i)) ?_ ?_
  · simp only [Cell.argStage]
    exact lit k hu
  · intro J Y σ hs j hj hjp hp
    simp only [Cell.argStage]
    exact (hx.pull hs).argStep (hL.pull hs) (hk.pull hs) (sk.pull hs) (hy.pull hs)
      (hu.pull hs) hp hjp.succ ((sn.pull hs).mono hj)

theorem parameter (hx : PC X x) (hL : PField X L) (hk : P X k) (sk : Small X k)
    (hy : PC X y) (hu : P X u) :
    PC X (fun i => Cell.parameter (x i) (y i) (u i)) :=
  hx.reg.argStage hL hk sk hy.reg hu hk sk

end ECSolve.Jet.PC
