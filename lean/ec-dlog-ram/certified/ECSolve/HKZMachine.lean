import ECSolve.HKZLLL

/-!
# A stack representation of the recursive Kannan reduction

Each call begins with the rank, the Gram matrix and a caller stack.
A return contains its integer result and the saved stack. Each waiting
frame stores a single Gram matrix, one change of basis and the stage
of the caller. An empty caller stack is the leaf labelled one.

Edges carry the increments of the node counter in the measured program.
The entry edge charges one for the reduction call. A successful test
also charges the nodes of the shortest-vector enumeration.
-/

namespace ECSolve.HKZ.Machine

open Matrix ECSolve.TraceCRT.BinaryPT
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change)
open DLog.Kannan (Step project onTail)
open DLog.ReductionSpec (Tail pair shorten)
open DLog.RationalLLL (lll sizeReduce)
open DLog.GramShortest (first search)
open DLog.QuasiNodes (nodes)

variable {N n f : ℕ}

def enter (G : QMat n) (s : Tree) : Tree :=
  .pair (.num 0) (.pair (.num n) (.pair (encode G) s))

def leave (M : ZMat n) (s : Tree) : Tree := .pair s (encode M)

def frame (last : Bool) (G : QMat (n+3)) (X : ZMat (n+3)) (s : Tree) : Tree :=
  .pair (encode last) (.pair (.num n) (.pair (encode G) (.pair (encode X) s)))

def dispatch (last : Bool) (G : QMat (n+3)) (X : ZMat (n+3)) (s : Tree) : Tree :=
  enter (project (change G X)) (frame last G X s)

def lift (G : QMat (n+3)) (X : ZMat (n+3)) (M : ZMat (n+2)) : ZMat (n+3) :=
  let U := X * onTail M
  U * sizeReduce (change G U)

def child (G : QMat (n+3)) (X : ZMat (n+3)) : ZMat (n+2) :=
  (DLog.Kannan.reduce (n+2) (project (change G X))).matrix

theorem lift_child (G : QMat (n+3)) (x : Step (n+3)) :
    lift G x.matrix (child G x.matrix) = (body G x).matrix := by
  simp only [lift, child, body, DLog.Kannan.tailStep, DLog.Kannan.save_matrix,
    DLog.FastMatrix.tabulate_eq]

/-- The branch taken after a successful comparison. -/
def finish (G : QMat (n+3)) (Y : ZMat (n+3)) (z : Fin (n+3) → ℤ) (s : Tree) : Tree :=
  if z = first (n+3) then leave Y s else
    let M := Y * DLog.PrimitiveColumn.extend z
    dispatch true G (M * lll (change G M)) s

/-- After the final call only the lift remains. An earlier return must
also check the first pair and may start a new projection. -/
def resume (last : Bool) (G : QMat (n+3)) (Y : ZMat (n+3)) (s : Tree) : Tree × ℕ :=
  if last then (leave Y s, 0) else
    let H := change G Y
    if 3 * H 0 0 ≤ 4 * H 1 1 then (finish G Y (search H) s, nodes H)
    else (dispatch false G (Y * pair H) s, 0)

/-- Reachable instructions of the stack program. The hypotheses on a
return are proved for each active call in `edge_child`. -/
inductive Edge (N : ℕ) : Tree → Tree → ℕ → Prop
  | zero (G : QMat 0) (s : Tree) : Edge N (enter G s) (leave 1 s (n := 0)) 1
  | one (G : QMat 1) (s : Tree) : Edge N (enter G s) (leave 1 s (n := 1)) 1
  | two {G : QMat 2} (s : Tree) (hg : Valid G) :
      Edge N (enter G s) (leave (DLog.RationalLLL.gauss G) s) 1
  | start {n : ℕ} {G : QMat (n+3)} (s : Tree) (hn : n+3 ≤ N) (hg : Valid G) :
      Edge N (enter G s) (dispatch false G (lll G) s) 1
  | back {n : ℕ} (last : Bool) {G : QMat (n+3)} {X : ZMat (n+3)} {M : ZMat (n+2)}
      (s : Tree) (hn : n+3 ≤ N) (hg : Valid G) (hx : IsUnit X) (hm : IsUnit M)
      (hu : IsUnit (lift G X M)) (ht : Tail (change G (lift G X M))) :
      Edge N (leave M (frame last G X s)) (resume last G (lift G X M) s).1
        (resume last G (lift G X M) s).2
  | idle (u : Tree) : Edge N (.pair (.num 1) u) (.pair (.num 1) u) 0

theorem edge_child {G : QMat (n+3)} {x : Step (n+3)} (ht : TailInput G x)
    (last : Bool) (s : Tree) (hn : n+3 ≤ N) (hg : Valid G) {h : ℕ} (hh : Diag G h) :
    Edge N (leave (child G x.matrix) (frame last G x.matrix s))
      (resume last G (body G x).matrix s).1 (resume last G (body G x).matrix s).2 := by
  obtain ⟨hx, hf, _⟩ := ht.bound hg hh
  have hm : IsUnit (child G x.matrix) :=
    (DLog.ReductionSpec.reduce_correct (n+2) _
      (DLog.ReductionSpec.project_valid (hg.change hx))).2.1
  obtain ⟨_, hu, ht', _⟩ := DLog.ReductionSpec.tailStep_spec
    (DLog.ReductionSpec.reduce_correct (n+2)) hg hx hf
  rw [← lift_child]
  exact .back last s hn hg hx hm (by rw [lift_child]; exact hu) (by rw [lift_child]; exact ht')

theorem loop_output {G : QMat (n+3)} {x : Step (n+3)} (hl : Loop G f x) :
    DLog.Kannan.improve (DLog.Kannan.reduce (n+2)) G f x = output G := by
  induction hl with
  | init => rfl
  | @failed f x _ hf ih =>
    simp only [accepted, body] at hf
    rw [DLog.Kannan.improve, if_neg hf] at ih
    exact ih

theorem accepted_output {G : QMat (n+3)} {x : Step (n+3)} (hl : Loop G (f+1) x)
    (ha : accepted G (body G x)) : body G x = output G := by
  have he := loop_output hl
  simp only [accepted, body] at ha
  rw [DLog.Kannan.improve, if_pos ha] at he
  exact he

theorem body_output {G : QMat (n+3)} (h : ¬finalNeeded G) :
    (DLog.Kannan.reduce (n+3) G).matrix = (output G).matrix := by
  have hz : search (change G (output G).matrix) = first (n+3) := not_not.mp h
  rw [DLog.Kannan.reduce]
  change (DLog.Kannan.finish (DLog.Kannan.reduce (n+2)) G (output G)).matrix = _
  simp only [DLog.Kannan.finish, if_pos hz]

theorem final_output {G : QMat (n+3)} (h : finalNeeded G) :
    (DLog.Kannan.reduce (n+3) G).matrix = (body G (finalInput G)).matrix := by
  rw [DLog.Kannan.reduce]
  change (DLog.Kannan.finish (DLog.Kannan.reduce (n+2)) G (output G)).matrix = _
  rw [DLog.Kannan.finish, if_neg h]
  rfl

theorem finish_yes {G : QMat (n+3)} (h : finalNeeded G) (s : Tree) :
    finish G (output G).matrix (search (change G (output G).matrix)) s =
      dispatch true G (finalInput G).matrix s := by
  simp only [finish, if_neg h, finalInput, DLog.Kannan.save_matrix, finalMatrix,
    DLog.FastMatrix.tabulate_eq]

theorem finish_no {G : QMat (n+3)} (h : ¬finalNeeded G) (s : Tree) :
    finish G (output G).matrix (search (change G (output G).matrix)) s =
      leave (output G).matrix s := by
  exact if_pos (not_not.mp h)

end ECSolve.HKZ.Machine
