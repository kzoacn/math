import ECSolve.ScalarFrequency
import ECSolve.TraceCRTProgram

/-!
# Uniform phase programs on bounded input families

The dimension may vary. Field access to the two coefficient arrays
is part of the input interface, so each coordinate must be readable by
a single uniform program. The solver certificate is stable under
pullback to larger programs.
-/

namespace ECSolve.Scalar

open ECSolve.TraceCRT.BinaryPT

variable {I J : Type} {X : I → Tree} {Y : J → Tree} {σ : J → I}

structure PPhase (X : I → Tree) {d : I → ℕ} (p : ∀ i, Phase (d i)) : Prop where
  dim : P X d
  dsmall : Small X d
  modulus : P X (fun i => (p i).m)
  lo : PF X (fun i => (p i).lo)
  len : PF X (fun i => (p i).len)
  linear : PF X (fun i => (p i).L)
  quadratic : PF₂ X (fun i => (p i).Q)
  constant : P X (fun i => (p i).c)

theorem PPhase.pull {d : I → ℕ} {p : ∀ i, Phase (d i)} (hp : PPhase X p) (s : Sub X Y σ) :
    PPhase Y (fun j => p (σ j)) where
  dim := hp.dim.pull s
  dsmall := hp.dsmall.pull s
  modulus := hp.modulus.pull s
  lo := fun {_ _ _} t {_} hx => hp.lo (s.trans t) hx
  len := fun {_ _ _} t {_} hx => hp.len (s.trans t) hx
  linear := fun {_ _ _} t {_} hx => hp.linear (s.trans t) hx
  quadratic := fun {_ _ _} t {_ _} hx hy => hp.quadratic (s.trans t) hx hy
  constant := hp.constant.pull s

structure Phase.Fits {d : ℕ} (p : Phase d) (D L M : ℕ) : Prop where
  dim : d ≤ D
  lo : p.lo = 0
  len : ∀ i, p.len i ≤ L
  pos : 0 < p.m
  modulus : p.m ≤ M
  reduced : p.Reduced

/-- A certificate for all requested phases, including the constant
negative characters used by the coefficient transform. -/
def PSolver (X : I → Tree) (D L M T : I → ℕ) (run : Solver) : Prop :=
  ∀ {J : Type} {Y : J → Tree} {σ : J → I}, Sub X Y σ →
    ∀ {d : J → ℕ} {p : ∀ j, Phase (d j)} {b : J → ℕ},
      PPhase Y p → P Y b →
      (∀ j, (p j).Fits (D (σ j)) (L (σ j)) (M (σ j))) →
      (∀ j, b j ≤ T (σ j)) → P Y (fun j => run (p j) (b j))

variable {D L M T : I → ℕ} {run : Solver}

theorem PSolver.pull (h : PSolver X D L M T run) (s : Sub X Y σ) :
    PSolver Y (D ∘ σ) (L ∘ σ) (M ∘ σ) (T ∘ σ) run :=
  fun {_ _ _} t {_ _ _} hp hb hf hu => h (s.trans t) hp hb hf hu

theorem PSolver.mono {D' L' M' T' : I → ℕ} (h : PSolver X D L M T run)
    (hd : ∀ i, D' i ≤ D i) (hl : ∀ i, L' i ≤ L i)
    (hm : ∀ i, M' i ≤ M i) (ht : ∀ i, T' i ≤ T i) :
    PSolver X D' L' M' T' run := by
  intro J Y σ s d p b hp hb hf hu
  refine h s hp hb ?_ (fun j => (hu j).trans (ht _))
  intro j
  obtain ⟨hd',h₀,hl',hp',hm',hr⟩ := hf j
  exact ⟨hd'.trans (hd _), h₀, fun i => (hl' i).trans (hl _), hp', hm'.trans (hm _), hr⟩

end ECSolve.Scalar
