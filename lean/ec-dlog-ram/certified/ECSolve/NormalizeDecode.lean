import ECSolve.NormalizeInputBits

/-!
# From an evaluator of a single prefix to the search callback

The two offsets are fixed constants. Reindexing during the search retains
the hypotheses about the normalized curve, the prescribed word, and the
upper bound for the prefix length.
-/

namespace ECSolve.Normalize
open ECSolve.Primary ECSolve.TraceCRT.BinaryPT

abbrev Evaluator :=
  (F : Presentation) → Chart.Input F.K → (B : ℕ) → {d m : ℕ} →
    0 < d → m < B^d → (Fin 2 → ℤ) → ℕ → F.K

def decode (eval : Evaluator) (F : Presentation) (B : ℕ) {d m : ℕ}
    (hd : 0 < d) (hsize : m < B^d) (C : Chart.Input F.K) : Driver.Prefixes F.K :=
  ⟨eval F C B hd hsize 0,eval F C B hd hsize Chart.Input.second⟩

namespace Bits

variable {I : Type} {X : I → Tree} {F : I → Presentation} {B d m : I → ℕ}

/-- A single query at one of the two distinguished offsets. -/
structure OnQueries (X : I → Tree) (F : I → Presentation) (B d m : I → ℕ)
    (hd : ∀ i, 0 < d i) (hsize : ∀ i, m i < B i ^ d i) (eval : Evaluator) : Prop where
  run : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, TraceCRT.BinaryPT.Sub X Y σ →
    ∀ (C : ∀ j, Chart.Input (F (σ j)).K) (hΔ : ∀ j, (C j).curve.Δ ≠ 0),
      (∀ j, Long (C j).P) → (∀ j, 9 ≤ Fintype.card (F (σ j)).K) →
      (∀ j, m (σ j) • (C j).P = 0) →
      (∀ j, m (σ j) • (C j).Q (hΔ j) = 0) →
      (∀ j, 12*d (σ j)+6 < addOrderOf (C j).P) →
      P Y (fun j => data (C j)) →
      ∀ u : Fin 2 → ℤ, (u = 0 ∨ u = Chart.Input.second) →
        ∀ N : J → ℕ, (∀ j, N j ≤ m (σ j)+1) → P Y N →
          P Y (fun j => eval (F (σ j)) (C j) (B (σ j)) (hd (σ j)) (hsize (σ j)) u (N j))

theorem OnQueries.callback {hd : ∀ i, 0 < d i} {hsize : ∀ i, m i < B i ^ d i}
    {eval : Evaluator} (h : OnQueries X F B d m hd hsize eval) :
    Callback X d m (fun i => decode eval (F i) (B i) (hd i) (hsize i)) where
  build := by
    intro J Y σ s C hΔ hlong hq hP hQ hord hC
    constructor
    · intro L Z τ t N hN hn
      exact h.run (s.trans t) (fun k => C (τ k)) (fun k => hΔ (τ k))
        (fun k => hlong (τ k)) (fun k => hq (τ k)) (fun k => hP (τ k))
        (fun k => hQ (τ k)) (fun k => hord (τ k)) (hC.pull t) 0 (Or.inl rfl) N hN hn
    intro L Z τ t N hN hn
    exact h.run (s.trans t) (fun k => C (τ k)) (fun k => hΔ (τ k))
      (fun k => hlong (τ k)) (fun k => hq (τ k)) (fun k => hP (τ k))
      (fun k => hQ (τ k)) (fun k => hord (τ k)) (hC.pull t)
      Chart.Input.second (Or.inr rfl) N (fun k => (hN k).trans (Nat.le_succ _)) hn

end Bits
end ECSolve.Normalize
