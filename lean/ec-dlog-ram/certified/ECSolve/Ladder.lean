import ECSolve.Grid

/-!
# A finite array implementation of the two-index recurrence

All accesses to the previous layer in a valid computation are in range.
Indices outside the required part of the array can have arbitrary values.
The recursive call is placed before tabulation, ensuring each level is
computed once.
-/

namespace ECSolve.Grid
variable {K : Type*}

abbrev Table (K : Type*) := Vector (Vector K 11) 5

def tabulate (c : Idx) (f : Idx → K) : Table K :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    f (c.1 + (i.val:ℤ) - 2, c.2 + (j.val:ℤ) - 5)

def fetch (c : Idx) (a : Table K) (p : Idx) : K :=
  let i := (p.1-c.1+2).toNat % 5
  let j := (p.2-c.2+5).toNat % 11
  a[i]'(by unfold i;omega) |>.get ⟨j,by unfold j;omega⟩

theorem fetch_tabulate {c p : Idx} (h : Near c p) (f : Idx → K) :
    fetch c (tabulate c f) p = f p := by
  unfold Near at h
  dsimp only [fetch,tabulate]
  rw [Vector.getElem_ofFn]
  change (Vector.ofFn _ : Vector K 11)[(p.2-c.2+5).toNat % 11]'(by omega) = _
  rw [Vector.getElem_ofFn]
  congr 1
  apply Prod.ext <;> dsimp only <;> omega

structure Rule (K : Type*) where
  seed : Idx → K
  combine : (Idx → K) → Idx → K

namespace Rule
variable (R : Rule K)

def update (get : Idx → K) (p : Idx) : K :=
  if small p then R.seed p else R.combine get p

def build : ℕ → Idx → Table K
  | 0, c => tabulate c (R.update (R.update R.seed))
  | t+1, c =>
    let a := build t (center c)
    tabulate c (R.update (fetch (center c) a))

def run (p : Idx) := fetch p (R.build (depth p) p) p

structure Realizes (truth : Idx → K) : Prop where
  base : ∀ p, small p = true → R.seed p = truth p
  step : ∀ p, small p = false → ∀ f, (∀ q, child p q → f q = truth q) →
    R.combine f p = truth p

namespace Realizes
variable {R} {truth : Idx → K} (H : R.Realizes truth)
include H

theorem apply {p : Idx} {get : Idx → K} (h : ∀ q, child p q → get q = truth q) :
    R.update get p = truth p := by
  rw [update]
  split
  next he => exact H.base _ he
  next he => exact H.step p (Bool.eq_false_iff.mpr he) get h

theorem first {p : Idx} (hp : Bounded 0 p) :
    R.update (R.update R.seed) p = truth p := by
  apply H.apply
  intro q hq
  apply H.apply
  exact fun r hr => H.base r (inner (start hp hq) hr)

theorem table (t : ℕ) {c p : Idx} (hc : Near c p) (hp : Bounded t p) :
    fetch c (R.build t c) p = truth p := by
  induction t generalizing c p with
  | zero => rw [build,fetch_tabulate hc];exact H.first hp
  | succ t ih =>
    rw [build,fetch_tabulate hc]
    apply H.apply
    exact fun q hq => ih (child_near hc hq) (child_bounded hp hq)

theorem correct (p : Idx) : R.run p = truth p :=
  H.table (depth p) (by unfold Near;omega) (at_depth p)

end Realizes

end Rule
end ECSolve.Grid
