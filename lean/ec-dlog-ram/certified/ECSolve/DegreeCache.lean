import ECSolve.DegreeSolve

/-!
# Storing expensive rows before the linear solve

One table contains the two ordinate rows of each marked point. The other
contains one prefix per sign vector. Only the two stored tables are
accessed when the linear equations are formed.
-/

namespace ECSolve.Degree.System

open ECSolve.Project

variable {ι K : Type*}

def tabulate (s : List ι) (f : ι → List K) : List (ι × List K) :=
  s.map (fun i => (i, f i))

def fetch [DecidableEq ι] (t : List (ι × List K)) (i : ι) : List K :=
  (t.lookup i).getD []

theorem fetch_tabulate [DecidableEq ι] {s : List ι} (f : ι → List K) {i : ι} (hi : i ∈ s) :
    fetch (tabulate s f) i = f i := by
  unfold fetch tabulate
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    by_cases he : i = j
    · subst j
      simp
    have ht := (List.mem_cons.mp hi).resolve_left he
    simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr he] using ih ht

def pairs (s : List ι) := s ×ˢ [true,false]

theorem pair_mem {s : List ι} (h : Layout s) (i : ι) (b : Bool) : (i,b) ∈ pairs s := by
  exact List.mem_product.mpr ⟨h.covers i, by cases b <;> simp⟩

variable [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

def cached (s : List ι) (k : ℕ) (y₀ : ι → K) (U : ι → Bool → List K)
    (u : (ι → Bool) → List K) : K :=
  let Y := tabulate (pairs s) (fun p => U p.1 p.2)
  let v := tabulate (branches s) u
  evaluate s k y₀ (fun i b => fetch Y (i,b)) (fetch v)

theorem cached_eq {s : List ι} (hs : Layout s) (k : ℕ) (y₀ : ι → K)
    (U : ι → Bool → List K) (u : (ι → Bool) → List K) :
    cached s k y₀ U u = evaluate s k y₀ U u := by
  have hU : (fun i b => fetch (tabulate (pairs s) (fun p => U p.1 p.2)) (i,b)) = U :=
    funext fun i => funext fun b => fetch_tabulate _ (pair_mem hs i b)
  have hu : fetch (tabulate (branches s) u) = u := by
    funext ε
    exact fetch_tabulate _ (List.mem_toFinset.mp (by rw [hs.branches_set]; exact Finset.mem_univ _))
  dsimp only [cached]
  rw [hU, hu]

end ECSolve.Degree.System
