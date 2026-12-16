import ECSolve.HKZGenerators

/-!
# Reachable Gram matrices in the improvement loop

A loop state records the remaining fuel and the matrix stored at entry.
The next state is reachable exactly on the failed-test branch. For each
state we bound the squared lengths relative to the original input, without
multiplying the coordinate heights of successive changes of basis.
-/

namespace ECSolve.HKZ

open Matrix
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change onPrefix)
open DLog.Kannan (Step save tailStep improve)
open DLog.ReductionSpec (pair shorten change_mul Ready)
open DLog.RationalLLL (lll)

variable {n d p h f : ℕ}

theorem leading_valid {n k : ℕ} {G : QMat n} (hg : Valid G) (hk : k ≤ n) :
    Valid (G.submatrix (Fin.castLE hk) (Fin.castLE hk)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨R, hr, he⟩ := gram_triangular hg
  have hG := DLog.GramData.leading_eq (k := k) (l := m) G hr he
  rw [DLog.GramData.leading, dif_pos hk] at hG
  exact ⟨_, hr.front_pos.det_pos.ne', hG⟩

theorem Height.leading {G : QMat n} (hs : Height G d p h) {k : ℕ} (hk : k ≤ n) :
    Height (G.submatrix (Fin.castLE hk) (Fin.castLE hk)) d p h := by
  obtain ⟨D, P, hd, hD, hp, hP, hi⟩ := hs.scale
  exact ⟨leading_valid hs.valid hk, fun i => hs.diag _, D, P, hd, hD, hp, hP, hi.submatrix _⟩

theorem Diag.prefix {G : QMat n} (hh : Diag G h) {k e : ℕ} (hk : k ≤ n) (he : h ≤ e)
    {M : ZMat k} (hm : Diag (change (G.submatrix (Fin.castLE hk) (Fin.castLE hk)) M) e) :
    Diag (change G (onPrefix n M)) e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [DLog.GramMatrix.onPrefix_eq]
  intro i
  cases i using Fin.addCases with
  | left i =>
    change Diag (change (G.submatrix (Fin.castAdd m) (Fin.castAdd m)) M) e at hm
    simpa [change, DLog.Realization.extend, DLog.Realization.pack, Matrix.mul_apply,
      Fin.sum_univ_add] using hm i
  | right i =>
    simpa [change, DLog.Realization.extend, DLog.Realization.pack, Matrix.mul_apply,
      Fin.sum_univ_add, Matrix.one_apply] using hh.mono he (Fin.natAdd k i)

theorem Diag.shorten {G : QMat (n+3)} (hh : Diag G h) (hg : Valid G) :
    Diag (change G (pair G)) (2+h) := by
  let hk : 2 ≤ n+3 := by omega
  let A := G.submatrix (Fin.castLE hk) (Fin.castLE hk)
  have hA : Diag A h := fun i => hh _
  exact hh.prefix hk (by omega) (hA.reduced (DLog.RationalLLL.gauss_isUnit A)
    (DLog.RationalLLL.planar A (leading_valid hg hk)))

/-- Constant and iteration bound used by the executable reduction. -/
def loopLimit (n : ℕ) := 4*n + 4

def start (G : QMat n) : Step n := save (lll G) true

def body (G : QMat (n+1)) (x : Step (n+1)) : Step (n+1) :=
  tailStep (DLog.Kannan.reduce n) G x

def output (G : QMat (n+3)) : Step (n+3) :=
  improve (DLog.Kannan.reduce (n+2)) G (loopLimit (n+3)) (start G)

def accepted (G : QMat (n+3)) (y : Step (n+3)) : Prop :=
  let H := change G y.matrix
  3 * H 0 0 ≤ 4 * H 1 1

/-- The loop entry and all successive failed-test transitions, including
the remaining counter. -/
inductive Loop (G : QMat (n+3)) : ℕ → Step (n+3) → Prop
  | init : Loop G (loopLimit (n+3)) (start G)
  | failed {f : ℕ} {x : Step (n+3)} (prev : Loop G (f+1) x)
      (ht : ¬ accepted G (body G x)) : Loop G f (shorten G (body G x))

def stepBits (n : ℕ) := 2*n + loopLimit n * (n+2)

theorem stepBits_mono : Monotone stepBits := by
  intro i j hij
  unfold stepBits loopLimit
  gcongr

theorem body_spec {G : QMat (n+1)} (hg : Valid G) {x : Step (n+1)}
    (hu : IsUnit x.matrix) (hf : x.finished = true)
    (hh : Diag G h) (hx : Diag (change G x.matrix) h) :
    IsUnit (body G x).matrix ∧ (body G x).finished = true ∧
      Diag (change G (body G x).matrix) (n+1+h) := by
  obtain ⟨hf', hu', htail, he⟩ := DLog.ReductionSpec.tailStep_spec
    (DLog.ReductionSpec.reduce_correct n) hg hu hf
  exact ⟨hu', hf', (hh.generators hu').tail htail (he.le.trans (hx 0))⟩

/-- The initial LLL adds at most `2*n` to the exponent. Each failed
comparison adds at most `n+2` for the suffix reduction and planar change. -/
theorem Loop.bound {G : QMat (n+3)} {x : Step (n+3)} (hl : Loop G f x)
    (hg : Valid G) (hh : Diag G h) :
    f ≤ loopLimit (n+3) ∧ IsUnit x.matrix ∧ x.finished = true ∧
      Diag (change G x.matrix) (h + 2*(n+3) + (loopLimit (n+3) - f)*(n+3+2)) := by
  induction hl with
  | init =>
    refine ⟨le_rfl, ?_, rfl, ?_⟩
    · rw [start, DLog.Kannan.save_matrix]
      exact DLog.RationalLLL.lll_isUnit G
    · rw [start, DLog.Kannan.save_matrix, Nat.sub_self, zero_mul]
      exact (hh.lll hg).mono (by omega)
  | @failed f x _ _ ih =>
    obtain ⟨hf, hu, hxf, hx⟩ := ih
    obtain ⟨hu', hf', hy⟩ := body_spec hg hu hxf (hh.mono (by omega)) hx
    have hu'' := DLog.ReductionSpec.shorten_unit G (y := body G x) hu'
    have hf'' := (DLog.ReductionSpec.shorten_finished G (body G x)).trans hf'
    refine ⟨by omega, hu'', hf'', ?_⟩
    rw [shorten, DLog.Kannan.save_matrix, change_mul,
      show loopLimit (n+3) - f = loopLimit (n+3) - (f+1) + 1 by omega,
      Nat.add_mul, one_mul]
    exact (hy.shorten (hg.change hu')).mono (by omega)

theorem Loop.entry {G : QMat (n+3)} {x : Step (n+3)} (hl : Loop G f x)
    (hg : Valid G) (hh : Diag G h) :
    IsUnit x.matrix ∧ x.finished = true ∧ Diag (change G x.matrix) (h + stepBits (n+3)) := by
  obtain ⟨_, hu, hf, hx⟩ := hl.bound hg hh
  refine ⟨hu, hf, hx.mono ?_⟩
  rw [stepBits, ← Nat.add_assoc]
  gcongr
  exact Nat.sub_le _ _

theorem output_ready {G : QMat (n+3)} (hg : Valid G) : Ready G (output G) := by
  obtain ⟨hr, hf⟩ := DLog.ReductionSpec.all_ranks DLog.RationalLLL.initial
    DLog.RationalLLL.preserves (n+2)
  have hb := zero_le_one.trans (DLog.ReductionSpec.cap_ge_one (n+2))
  exact (DLog.ReductionSpec.improve_spec DLog.RationalLLL.initial DLog.RationalLLL.planar
    hr hb hf hg).1

private theorem exit_state {G : QMat (n+3)} {x : Step (n+3)} (hl : Loop G f x)
    (hs : (improve (DLog.Kannan.reduce (n+2)) G f x).finished = true) :
    ∃ k y, Loop G (k+1) y ∧ accepted G (body G y) ∧
      body G y = improve (DLog.Kannan.reduce (n+2)) G f x := by
  induction f generalizing x with
  | zero => simp [improve] at hs
  | succ f ih =>
    rw [improve] at hs ⊢
    dsimp only at hs ⊢
    split at hs
    · rename_i ht
      exact ⟨f, x, hl, ht, by rw [if_pos ht]; rfl⟩
    · rename_i ht
      rw [if_neg ht]
      exact ih (hl.failed ht) hs

theorem output_bound {G : QMat (n+3)} (hg : Valid G) (hh : Diag G h) :
    Diag (change G (output G).matrix) (n+3+(h+stepBits (n+3))) := by
  obtain ⟨k, y, hl, _, he⟩ := exit_state (Loop.init (G := G)) (output_ready hg).1
  obtain ⟨hu, hf, hb⟩ := hl.entry hg hh
  rw [output, ← he]
  exact (body_spec hg hu hf (hh.mono (Nat.le_add_right _ _)) hb).2.2

end ECSolve.HKZ
