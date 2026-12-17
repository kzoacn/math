import ECSolve.IntegralTaylorProgram

/-!
# Uniform binary program for the tensor rule

A single natural index visits the entire grid in radix 2N + 1. The
analytical certificate is absent from the program hypotheses. Uniform
computability of the input function is needed only on the actual grid.
-/

namespace ECSolve.Integral

open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT

variable {I : Type} {α : I → Type} [∀ i, Pack (α i)]

/-- A uniform evaluator of rational samples with coordinate access to
the argument. The dimension can vary with the original input. -/
def RationalOracle (X : I → Tree) (f : ∀ i, (α i → ℚ) → Pair) : Prop :=
  ∀ {J : Type} {Y : J → Tree} {σ : J → I}, BinaryPT.Sub X Y σ →
    ∀ {x : ∀ t, α (σ t) → ℚ}, PF Y x → P Y (fun t => f (σ t) (x t))

/-- Restricted form of the input requirement. -/
def GridOracle (X : I → Tree) (D : I → ℕ) (f : ∀ i, (α i → ℚ) → Pair) : Prop :=
  ∀ {J : Type} {Y : J → Tree} {σ : J → I}, BinaryPT.Sub X Y σ →
    ∀ {v : ∀ t, α (σ t) → Fin (D (σ t)+1)}, PF Y v →
      P Y (fun t => f (σ t) (point (v t)))

variable {X : I → Tree} {f : ∀ i, (α i → ℚ) → Pair} {D s n : I → ℕ}

theorem RationalOracle.grid (h : RationalOracle X f) (hd : P X D) : GridOracle X D f := by
  intro J Y σ he v hv
  refine h he (x := fun t => point (v t)) ?_
  intro L Z τ ht k hk
  exact Program.node_program (hd.pull (he.trans ht)) (hv ht hk)

namespace Program

def coordinates {A : Type} {m : ℕ} (e : A ≃ Fin m) (d : ℕ) :
    Fin ((d+1)^m) ≃ (A → Fin (d+1)) :=
  finFunctionFinEquiv.symm.trans (e.symm.arrowCongr (Equiv.refl _))

theorem coordinates_val {A : Type} {m d : ℕ} (e : A ≃ Fin m) (j : Fin ((d+1)^m)) (i : A) :
    (coordinates e d j i).val = j.val / (d+1)^(e i).val % (d+1) := rfl

theorem coordinates_weight {A : Type} [Fintype A] {m d : ℕ} (e : A ≃ Fin m)
    (j : Fin ((d+1)^m)) :
    tensorWeight (coordinates e d j) =
      ∏ i, weight ((finFunctionFinEquiv (m := d+1) (n := m)).symm j i) :=
  Fintype.prod_equiv e _ _ fun _ => rfl

theorem digit_program (hd : P X D) (hs : Small X s)
    {j : ∀ i, Fin ((D i+1)^(s i))} (hj : P X j) :
    PF X (fun i => (finFunctionFinEquiv (m := D i+1) (n := s i)).symm (j i)) := by
  intro J Y σ he k hk
  have hl := (hs.pull he).mono (g := fun t => (k t).val) fun t => (k t).isLt.le
  have hu := hd.succ.pull he
  exact ((hj.finVal.pull he).ndiv (hu.npow hk.finVal hl)).nmod hu

theorem coordinates_program (hd : P X D) (hs : Small X s)
    {e : ∀ i, α i ≃ Fin (s i)} (he : PF X (fun i a => e i a))
    {j : ∀ i, Fin ((D i+1)^(s i))} (hj : P X j) :
    PF X (fun i => coordinates (e i) (D i) (j i)) := by
  intro J Y σ ht k hk
  exact digit_program hd hs hj ht (he ht hk)

omit [∀ i, Pack (α i)] in
theorem coordinates_weight_program [∀ i, Fintype (α i)]
    (hd : P X D) (hb : Small X D) (hm : P X s) (hs : Small X s)
    (e : ∀ i, α i ≃ Fin (s i)) {j : ∀ i, Fin ((D i+1)^(s i))} (hj : P X j) :
    P X (fun i => tensorWeight (coordinates (e i) (D i) (j i))) := by
  simp only [coordinates_weight]
  refine hm.qprodFin hs ?_
  intro J Y σ ht k hk
  exact weight_program (hd.pull ht) (hb.pull ht) (digit_program hd hs hj ht hk)

variable [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- A compiled grid program. The number of iterations is exactly the
cardinality of the grid. A polynomial in that number is allowed by the
hypothesis on visits. -/
theorem evalAt_grid_program
    {e : ∀ i, α i ≃ Fin (s i)} (he : PF X (fun i a => e i a))
    (hm : P X s) (hs : Small X s) {r : I → ℚ} (hr : P X r)
    (hn : P X n) (hb : Small X n) (hv : Small X (fun i => visits (s i) (n i)))
    (hf : GridOracle X (fun i => 2*n i) f) :
    P X (fun i => evalAt (r i) (n i) (f i)) := by
  have hd := (P.const X 2).nmul hn
  have hd' := (Small.const X 2).mul hb
  have hc : P X (fun i => visits (s i) (n i)) := hd.succ.npow hm hs
  have ht : P X (fun i => ∑ j : Fin (visits (s i) (n i)),
      summand (r i) (n i) (f i) (coordinates (e i) (2*n i) j)) := by
    refine hc.qpairSumFin hv ?_
    intro J Y σ hσ j hj
    have hw := coordinates_weight_program (hd.pull hσ) (hd'.pull hσ) (hm.pull hσ)
      (hs.pull hσ) (fun t => e (σ t)) hj
    have hx := hf hσ (v := fun t => coordinates (e (σ t)) (2*n (σ t)) (j t)) (by
      intro L Z τ hτ k hk
      exact digit_program (hd.pull hσ) (hs.pull hσ) hj hτ (he (hσ.trans hτ) hk))
    exact scale_program hw (taylor_program (scale_program (hr.pull hσ) hx)
      (hn.pull hσ) (hb.pull hσ))
  apply ht.congr
  intro i
  exact Fintype.sum_equiv (coordinates (e i) (2*n i)) _ _ fun _ => rfl

theorem evalAt_program
    {e : ∀ i, α i ≃ Fin (s i)} (he : PF X (fun i a => e i a))
    (hm : P X s) (hs : Small X s) {r : I → ℚ} (hr : P X r)
    (hn : P X n) (hb : Small X n) (hv : Small X (fun i => visits (s i) (n i)))
    (hf : RationalOracle X f) : P X (fun i => evalAt (r i) (n i) (f i)) :=
  evalAt_grid_program (e := e) he hm hs hr hn hb hv (hf.grid ((P.const X 2).nmul hn))

/-- The fixed precision schedule also computes its own approximation
to pi. No tables or analytic witnesses occur in the input. -/
theorem eval_program
    {e : ∀ i, α i ≃ Fin (s i)} (he : PF X (fun i a => e i a))
    (hm : P X s) (hs : Small X s) (hn : P X n) (hb : Small X n)
    (hv : Small X (fun i => (2^23*n i+1)^(s i))) (hf : RationalOracle X f) :
    P X (fun i => eval (n i) (f i)) :=
  evalAt_program (e := e) he hm hs (pi_program hn hb)
    ((P.const X (2^22)).nmul hn) ((Small.const X (2^22)).mul hb)
    (hv.congr fun _ => (visits_eval _ _).symm) hf

end Program

end ECSolve.Integral
