import ECSolve.ColumnsBitsGrid
import ECSolve.ColumnsTable

/-!
# A polynomial program for the rank-two net

The initial center is obtained by repeated Euclidean division by two.
The loop works back to the requested center with five rows of eleven
entries. Its length is the ceiling binary logarithm of the larger absolute
coefficient, with zero iterations when both coefficients vanish.
-/

namespace ECSolve.Columns.Bits

open ECSolve.TraceCRT.BinaryPT ECSolve.Grid

scoped instance packVector {α : Type} [Pack α] {n : ℕ} : Pack (Vector α n) :=
  ⟨fun a => encode (List.ofFn a.get)⟩

variable {I : Type} {X : I → Tree}

section Vectors

variable {α : I → Type} [∀ i, Pack (α i)] {n : I → ℕ}

theorem vector_bound (h : Bounded X α) (hs : Small X n) :
    Bounded X (fun i => Vector (α i) (n i)) := by
  obtain ⟨k,hk⟩ := h.list hs
  exact ⟨k, fun i a => hk i ⟨List.ofFn a.get, List.length_ofFn.le⟩⟩

theorem vector {f : ∀ i, Fin (n i) → α i}
    (hn : P X n) (hs : Small X n) (hf : PF X f) :
    P X (fun i => Vector.ofFn (f i)) := by
  refine (hn.ofFn hs hf).of_encode fun i => ?_
  change _ = encode (List.ofFn (Vector.ofFn (f i)).get)
  rw [show (Vector.ofFn (f i)).get = f i from funext (vector_get _)]

theorem vector_read {v : ∀ i, Vector (α i) (n i)} {j : ∀ i, Fin (n i)}
    (hv : P X v) (hj : P X j) : P X (fun i => (v i).get (j i)) := by
  have hl : P X (fun i => List.ofFn (v i).get) := hv
  exact hl.ofFn_entries (.self X) hj

end Vectors

section Table

variable {K : I → Type} [∀ i, Pack (K i)] {c p : I → Idx}
    {a : ∀ i, Grid.Table (K i)} {f : ∀ i, Idx → K i}

theorem table_bound (h : Bounded X K) : Bounded X (fun i => Grid.Table (K i)) :=
  vector_bound (vector_bound h (Small.const X 11)) (Small.const X 5)

theorem table (hc : P X c) (hf : PF X f) :
    P X (fun i => Grid.tabulate (c i) (f i)) := by
  unfold Grid.tabulate
  refine vector (P.const X 5) (Small.const X 5) ?_
  intro J Y σ h a ha
  refine vector (P.const Y 11) (Small.const Y 11) ?_
  intro L Z τ g b hb
  have ht := hc.pull (h.trans g)
  apply hf (h.trans g)
  exact ((ht.fst.iadd (ha.pull g).finVal.intCast).isub (P.const Z (2 : ℤ))).pair
    ((ht.snd.iadd hb.finVal.intCast).isub (P.const Z (5 : ℤ)))

theorem fetch (hc : P X c) (ha : P X a) (hp : P X p) :
    P X (fun i => Grid.fetch (c i) (a i) (p i)) := by
  have hi := ((hp.fst.isub hc.fst).iadd (P.const X (2 : ℤ))).itoNat.nmod (P.const X 5)
  have hj := ((hp.snd.isub hc.snd).iadd (P.const X (5 : ℤ))).itoNat.nmod (P.const X 11)
  exact vector_read (vector_read ha (hi.finMk (fun _ => Nat.mod_lt _ (by decide : 0 < 5))))
    (hj.finMk (fun _ => Nat.mod_lt _ (by decide : 0 < 11)))

theorem fetchFn (hc : P X c) (ha : P X a) : PF X (fun i => Grid.fetch (c i) (a i)) :=
  fun {_ _ _} h {_} hp => fetch (hc.pull h) (ha.pull h) hp

end Table

def shrink (c : Idx) (n : ℕ) : Idx := (c.1 / 2^n, c.2 / 2^n)

theorem shrink_zero (c : Idx) : shrink c 0 = c := by simp [shrink]

theorem shrink_succ (c : Idx) (n : ℕ) : shrink c (n+1) = Grid.center (shrink c n) := by
  have hn : (0:ℤ) ≤ 2^n := pow_nonneg (by decide) _
  simp only [shrink, Grid.center, pow_succ, Int.ediv_ediv_of_nonneg hn]

theorem shrinking {c : I → Idx} {n : I → ℕ} (hc : P X c) (hn : P X n) (hs : Small X n) :
    P X (fun i => shrink (c i) (n i)) := by
  have h := (P.const X (2 : ℤ)).ipow hn hs
  exact (hc.fst.idiv h).pair (hc.snd.idiv h)

theorem next_table {K : Type} (R : Grid.Rule K) (c : Idx) {n j : ℕ} (hj : j < n) :
    let q := shrink c (n-(j+1))
    Grid.tabulate q (R.update (Grid.fetch (Grid.center q) (R.build j (shrink c (n-j))))) =
      R.build (j+1) q := by
  dsimp only
  rw [Rule.build, ← shrink_succ, show n-(j+1)+1 = n-j by omega]

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    {C : ∀ i, Chart.Input (K i)} {p : I → Idx}
    (hK : PField X K) (hC : P X (fun i => source (C i)))

include hK hC

theorem first_grid {c : I → Idx} (hc : P X c) :
    P X (fun i => (C i).rule.build 0 (c i)) := by
  simp only [Grid.Rule.build]
  apply table hc
  intro J Y σ h a ha
  refine update (hK.pull h) (hC.pull h) ?_ ha
  intro L Z τ g b hb
  refine update (hK.pull (h.trans g)) (hC.pull (h.trans g)) ?_ hb
  intro M R φ t c he
  exact seed (hK.pull ((h.trans g).trans t)) (hC.pull ((h.trans g).trans t)) he

theorem next_grid {c : I → Idx} {a : ∀ i, Grid.Table (K i)} (hc : P X c) (ha : P X a) :
    P X (fun i => Grid.tabulate (c i)
      ((C i).rule.update (Grid.fetch (Grid.center (c i)) (a i)))) := by
  apply table hc
  intro J Y σ h b hb
  refine update (hK.pull h) (hC.pull h) ?_ hb
  intro L Z τ g v hv
  exact fetch (center (hc.pull (h.trans g))) (ha.pull (h.trans g)) hv

theorem build_grid {c : I → Idx} {n : I → ℕ} (hc : P X c) (hn : P X n) (hs : Small X n) :
    P X (fun i => (C i).rule.build (n i) (c i)) := by
  let st (i : I) (j : ℕ) := (C i).rule.build j (shrink (c i) (n i-j))
  obtain ⟨k,hk⟩ := table_bound hK.bounded
  refine (hn.loop (A := fun i _ => Grid.Table (K i)) hs st
    ⟨k,fun i _ _ => hk i _⟩ ?_ ?_).congr ?_
  · exact first_grid hK hC (shrinking hc hn hs)
  · intro J Y σ h j hj hp ha
    have hc' := shrinking (hc.pull h) ((hn.pull h).nsub hp.succ)
      ((hs.pull h).sub (fun t => j t + 1))
    exact (next_grid (hK.pull h) (hC.pull h) hc' ha).congr
      fun t => next_table _ _ (hj t)
  · intro i
    rw [show st i (n i) = (C i).rule.build (n i) (shrink (c i) (n i - n i)) from rfl,
      Nat.sub_self, shrink_zero]

theorem evaluate (hp : P X p) :
    P X (fun i => (C i).evaluate (p i).1 (p i).2) :=
  fetch hp (build_grid hK hC hp (depth hp) (depth_small hp)) hp

theorem evalFn : PF X (fun i (v : Idx) => (C i).evaluate v.1 v.2) :=
  fun {_ _ _} h {_} hv => evaluate (hK.pull h) (hC.pull h) hv

theorem evalW {v : I → Fin 2 → ℤ} (hv : P X (fun i => (v i 1, v i 0))) :
    P X (fun i => (C i).evalW (v i)) :=
  evaluate (p := fun i => (v i 1, v i 0)) hK hC hv

end ECSolve.Columns.Bits
