/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/MeasuredShortest.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.QuasiNodes

/-!
# Shortest-vector search and its node count in a single pass

Use the same descending interval traversal and strict incumbent update as
`GramShortest.search`. The extra natural-number register counts calls to
`visit`, including the root and prefixes with no feasible extension.
-/

namespace DLog.MeasuredShortest

open DLog.RationalGeometry (QMat)
open DLog.RationalCenters (blockCenter blockSq)
open DLog.GramShortest (bounds consider vector normSq)

variable {n : ℕ}

private abbrev State := List ℤ × ℕ

/-- A tail-recursive interval fold. The state is passed directly from one
child to the next without materializing the family of child results. -/
private def sweep (lo : ℤ) (step : ℤ → State → State) : ℕ → State → State
  | 0, acc => acc
  | k + 1, acc => sweep lo step k (step (lo + k) acc)

private theorem sweep_eq (lo : ℤ) (step : ℤ → State → State)
    (f : ℤ → List ℤ → List ℤ) (cost : ℤ → ℕ)
    (hs : ∀ i b a, step i (b, a) = (f i b, a + cost i))
    (count : ℕ) (b : List ℤ) (a : ℕ) :
    sweep lo step count (b, a) =
      (GramShortest.sweep lo f count b, a + ∑ j ∈ Finset.range count, cost (lo + j)) := by
  induction count generalizing b a with
  | zero => simp [sweep, GramShortest.sweep]
  | succ k ih =>
    rw [sweep, GramShortest.sweep, hs, ih, Finset.sum_range_succ]
    exact Prod.ext rfl (by dsimp only; omega)

private theorem bounds_eq (c q E : ℚ) :
    ExactBall.rationalInterval c q E =
      (Finset.range (bounds c q E).2).map
        (Nat.castEmbedding.trans (addLeftEmbedding (bounds c q E).1)) := by
  unfold bounds ExactBall.rationalInterval
  split <;> simp [ExactBall.integerInterval]

/-- Increment the counter on entry, before inspecting the branching interval. -/
def visit (G : QMat n) (center : List ℤ → ℚ) :
    List ℚ → ℚ → List ℤ → (List ℤ × ℕ) → List ℤ × ℕ
  | [], _, z, acc => (consider G z acc.1, acc.2 + 1)
  | q :: t, E, z, acc =>
    let c := center z
    let (lo, count) := bounds c q E
    sweep lo (fun i => visit G center t (E - q * ((i : ℚ) - c) ^ 2) (i :: z))
      count (acc.1, acc.2 + 1)

/-- At any prefix, the additional charge is exactly the size of its subtree.
The incoming incumbent affects the returned vector but never the node count. -/
theorem visit_eq (G : QMat n) (center : List ℤ → ℚ) (sq : List ℚ) (B : ℚ)
    {t : List ℚ} {E : ℚ} {z : List ℤ} (hz : ExactBall.rationalState center sq B z = (t, E))
    (b : List ℤ) (a : ℕ) :
    visit G center t E z (b, a) =
      (GramShortest.visit G center t E z b,
       a + ExactBall.nodeCount (ExactBall.rationalChoices center sq B) t.length z) := by
  induction t generalizing z E b a with
  | nil => rfl
  | cons q t ih =>
    let c := center z
    let step (i : ℤ) := visit G center t (E - q * ((i : ℚ) - c) ^ 2) (i :: z)
    let f (i : ℤ) := GramShortest.visit G center t (E - q * ((i : ℚ) - c) ^ 2) (i :: z)
    let cost (i : ℤ) := ExactBall.nodeCount
      (ExactBall.rationalChoices center sq B) t.length (i :: z)
    have hs (i : ℤ) (w : List ℤ) (u : ℕ) : step i (w, u) = (f i w, u + cost i) :=
      ih (by rw [ExactBall.rationalState, hz]) w u
    have hc : ExactBall.rationalChoices center sq B z =
        ExactBall.rationalInterval c q E := by rw [ExactBall.rationalChoices, hz]
    rw [List.length_cons, ExactBall.nodeCount, hc, bounds_eq, Finset.sum_map, ← Nat.add_assoc]
    exact sweep_eq (bounds c q E).1 step f cost hs (bounds c q E).2 b (a + 1)

/-- Return the coefficients in original basis order alongside the node count. -/
@[noinline] def search (G : QMat n) : (Fin n → ℤ) × ℕ :=
  let e := GramShortest.first n
  let r := visit G (blockCenter G 0 (fun _ => 0)) (blockSq G) (normSq G e) []
    (List.ofFn e, 0)
  (vector n r.1, r.2)

theorem search_eq (G : QMat (n + 1)) :
    search G = (GramShortest.search G, QuasiNodes.nodes G) := by
  dsimp only [search]
  rw [visit_eq G _ (blockSq G) (normSq G (GramShortest.first (n + 1))) (z := []) rfl,
    zero_add]
  rfl

end DLog.MeasuredShortest
