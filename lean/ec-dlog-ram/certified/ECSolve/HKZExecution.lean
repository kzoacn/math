import ECSolve.HKZStackBounds

/-!
# Replaying the measured reduction on the finite controller

The induction follows the actual nested calls. Each descent saves one
frame. Each return receives precisely the matrix produced by that child.
At a successful comparison the search contributes exactly the measured
number of visited nodes, with a final projection only when the first
coordinate vector is replaced.
-/

namespace ECSolve.HKZ.Machine

open Matrix ECSolve.TraceCRT.BinaryPT
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.Kannan (Step project)
open DLog.ReductionSpec (shorten loopWork lastWork)

variable {N n k f : ℕ}

def loopCharge (G : QMat (n+3)) (f : ℕ) (x : Step (n+3)) :=
  loopWork (DLog.Kannan.reduce (n+2)) (DLog.ReductionSpec.cost (n+2)) G f x

def childCharge (G : QMat (n+3)) (x : Step (n+3)) :=
  DLog.ReductionSpec.cost (n+2) (project (change G x.matrix))

def searchCharge (G : QMat (n+3)) := DLog.QuasiNodes.nodes (change G (output G).matrix)

def extraCharge (G : QMat (n+3)) :=
  lastWork (DLog.ReductionSpec.cost (n+2)) G (output G)

theorem charge_split (G : QMat (n+3)) :
    DLog.ReductionSpec.cost (n+3) G =
      1 + (loopCharge G (loopLimit (n+3)) (start G) + (searchCharge G + extraCharge G)) := by
  rw [DLog.ReductionSpec.cost]
  change 1 + loopCharge G (loopLimit (n+3)) (start G) + extraCharge G + searchCharge G = _
  omega

theorem loop_charge_yes {G : QMat (n+3)} {x : Step (n+3)} (h : accepted G (body G x)) :
    loopCharge G (f+1) x = childCharge G x := by
  simp only [accepted, body] at h
  rw [loopCharge, loopWork]; dsimp only; rw [if_pos h, add_zero]
  rfl

theorem loop_charge_no {G : QMat (n+3)} {x : Step (n+3)} (h : ¬accepted G (body G x)) :
    loopCharge G (f+1) x = childCharge G x + loopCharge G f (shorten G (body G x)) := by
  simp only [accepted, body] at h
  rw [loopCharge, loopWork]; dsimp only; rw [if_neg h]
  rfl

theorem extra_yes {G : QMat (n+3)} (h : finalNeeded G) :
    extraCharge G = childCharge G (finalInput G) := by
  simp only [extraCharge, lastWork, if_neg h, childCharge, finalInput, finalMatrix,
    DLog.Kannan.save_matrix]

theorem extra_no {G : QMat (n+3)} (h : ¬finalNeeded G) : extraCharge G = 0 := by
  have hz : DLog.GramShortest.search (change G (output G).matrix) =
      DLog.GramShortest.first (n+3) := not_not.mp h
  simp only [extraCharge, lastWork, if_pos hz]

theorem resume_accepted {G : QMat (n+3)} {x : Step (n+3)} (hl : Loop G (f+1) x)
    (h : accepted G (body G x)) (s : Tree) :
    resume false G (body G x).matrix s =
      (finish G (output G).matrix (DLog.GramShortest.search (change G (output G).matrix)) s,
        searchCharge G) := by
  have he := accepted_output hl h
  simp only [accepted] at h
  simp only [resume, Bool.false_eq_true, ↓reduceIte, if_pos h, searchCharge]
  rw [he]

theorem resume_failed {G : QMat (n+3)} {x : Step (n+3)} (h : ¬accepted G (body G x)) (s : Tree) :
    resume false G (body G x).matrix s =
      (dispatch false G (shorten G (body G x)).matrix s, 0) := by
  simp only [accepted] at h
  simp only [resume, Bool.false_eq_true, ↓reduceIte, if_neg h, shorten, DLog.Kannan.save_matrix]

/-- Completeness for the calls of rank k reached from this fixed root. -/
def Replays (G : QMat N) (k : ℕ) : Prop :=
  ∀ (H : QMat k), Call G H → ∀ s,
    CallRun N (room G k s) (enter H s) (leave (DLog.Kannan.reduce k H).matrix s)
      (DLog.ReductionSpec.cost k H)

section Recursive

variable {G : QMat N} {H : QMat (n+3)}

theorem child_run (ih : Replays G (n+2)) (hg : Valid G) (hc : Call G H)
    {x : Step (n+3)} (ht : TailInput H x) (last : Bool) (s : Tree) :
    CallRun N (room G (n+3) s) (dispatch last H x.matrix s)
      (leave (child H x.matrix) (frame last H x.matrix s)) (childCharge H x) :=
  (ih _ (hc.child ht) (frame last H x.matrix s)).mono (room_child hc hg ht last s)

theorem final_run (ih : Replays G (n+2)) (hg : Valid G) (hc : Call G H)
    (h : finalNeeded H) (s : Tree) :
    ResumeRun N (room G (n+3) s) (dispatch true H (finalInput H).matrix s)
      (leave (DLog.Kannan.reduce (n+3) H).matrix s) (extraCharge H) := by
  obtain ⟨hn, hh⟩ := hc.depth (height_of_width hg)
  have hp := child_run ih hg hc (.finish h) true s
  have he := edge_child (.finish h) true s hn hh.valid hh.diag
  have hw := room_leave hc hg s
  rw [final_output h] at hw ⊢
  rw [extra_yes h]
  simp only [resume, ↓reduceIte] at he
  simpa only [add_zero] using hp.finish he hw

theorem loop_run (ih : Replays G (n+2)) (hg : Valid G) (hc : Call G H)
    {x : Step (n+3)} (hl : Loop H f x) (s : Tree) :
    ResumeRun N (room G (n+3) s) (dispatch false H x.matrix s)
      (leave (DLog.Kannan.reduce (n+3) H).matrix s)
      (loopCharge H f x + (searchCharge H + extraCharge H)) := by
  obtain ⟨hn, hh⟩ := hc.depth (height_of_width hg)
  induction f generalizing x with
  | zero =>
    have hf := (output_ready hh.valid).1
    rw [← loop_output hl, DLog.Kannan.improve] at hf
    contradiction
  | succ f hi =>
    have hp := child_run ih hg hc (.loop hl) false s
    have he := edge_child (.loop hl) false s hn hh.valid hh.diag
    by_cases ha : accepted H (body H x)
    · rw [loop_charge_yes ha]
      rw [resume_accepted hl ha] at he
      by_cases hz : finalNeeded H
      · rw [finish_yes hz] at he
        exact hp.resume he (final_run ih hg hc hz s)
      · rw [finish_no hz, ← body_output hz] at he
        rw [extra_no hz, add_zero]
        exact hp.finish he (room_leave hc hg s)
    · rw [loop_charge_no ha, Nat.add_assoc]
      rw [resume_failed ha] at he
      have hnext := hi (hl.failed ha)
      simpa only [zero_add] using hp.resume he hnext

theorem successor_run (ih : Replays G (n+2)) (hg : Valid G) : Replays G (n+3) := by
  intro H hc s
  obtain ⟨hn, hh⟩ := hc.depth (height_of_width hg)
  have hp := loop_run ih hg hc .init s
  rw [charge_split]
  apply hp.start (room_enter hc hg s)
  rw [start, DLog.Kannan.save_matrix]
  exact .start s hn hh.valid

end Recursive

theorem all_runs {G : QMat N} (hg : Valid G) : ∀ k, Replays G k
  | 0 => by
    intro H hc s
    have hw := room_leave hc hg s
    simp only [DLog.Kannan.reduce, DLog.Kannan.save_matrix, DLog.ReductionSpec.cost] at hw ⊢
    exact .leaf (room_enter hc hg s) hw (.zero H s)
  | 1 => by
    intro H hc s
    have hw := room_leave hc hg s
    simp only [DLog.Kannan.reduce, DLog.Kannan.save_matrix, DLog.ReductionSpec.cost] at hw ⊢
    exact .leaf (room_enter hc hg s) hw (.one H s)
  | 2 => by
    intro H hc s
    have hw := room_leave hc hg s
    simp only [DLog.Kannan.reduce, DLog.Kannan.save_matrix, DLog.ReductionSpec.cost] at hw ⊢
    exact .leaf (room_enter hc hg s) hw (.two s (hc.height (height_of_width hg)).valid)
  | n+3 => successor_run (all_runs hg (n+2)) hg

/-- The controller reaches the same matrix and the same charge as the
measured reduction, using a stack of explicitly bounded binary width. -/
theorem execution {G : QMat N} (hg : Valid G) :
    ∃ t, Walk N (room G N (.num 1)) (enter G (.num 1))
      (leave (ECSolve.HKZ.reduce N G) (.num 1)) (ECSolve.HKZ.cost N G) t ∧
        t ≤ 2*budget N ∧ ECSolve.HKZ.cost N G ≤ 2*budget N := by
  simp only [ECSolve.HKZ.reduce, ECSolve.HKZ.cost, ECSolve.HKZ.run_eq]
  obtain ⟨t, ht, hu⟩ := all_runs hg N G .root (.num 1)
  have hc := budget_cost hg
  exact ⟨t, ht, by omega, by omega⟩

end ECSolve.HKZ.Machine
