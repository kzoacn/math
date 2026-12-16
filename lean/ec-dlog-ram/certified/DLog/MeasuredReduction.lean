/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/MeasuredReduction.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.MeasuredShortest
import DLog.KannanCost

/-!
# A reduction that also reports its work during the same traversal

The recursion does not call the stand-alone cost functions. It charges
each Kannan call once and visits the same nodes in every enumeration.
The last theorem identifies both the returned table and the count on
arbitrary rational inputs, even without positive definiteness.
-/

namespace DLog.MeasuredReduction

open Matrix DLog.ReductionSpec
open DLog.RationalGeometry (QMat)
open DLog.FastMatrix (tabulate)
open DLog.GramMatrix (change)

open DLog.Kannan (Step onTail save project)

variable {n : ℕ}

abbrev Reduction (n : ℕ) := QMat n → Step n × ℕ

def tail (r : Reduction n) (G : QMat (n+1)) (x : Step (n+1)) : Step (n+1) × ℕ :=
  let H := change G x.matrix
  let y := r (project H)
  let M := tabulate (x.matrix * onTail y.1.matrix)
  let N := RationalLLL.sizeReduce (change G M)
  (save (M*N) (x.finished && y.1.finished), y.2)

theorem tail_eq {r : Reduction n} {red : QMat n → Step n} {fee : QMat n → ℕ}
    (h : ∀ H, r H = (red H, fee H)) (G : QMat (n+1)) (x : Step (n+1)) :
    tail r G x = (Kannan.tailStep red G x, fee (project (change G x.matrix))) := by
  simp only [tail, h, Kannan.tailStep]

def loop (r : Reduction (n+2)) (G : QMat (n+3)) :
    ℕ → Step (n+3) → Step (n+3) × ℕ
  | 0, x => ({x with finished := false}, 0)
  | f+1, x =>
    let y := tail r G x
    let H := change G y.1.matrix
    if 3 * H 0 0 ≤ 4 * H 1 1 then y else
      let a := loop r G f (shorten G y.1)
      (a.1, y.2 + a.2)

theorem loop_eq {r : Reduction (n+2)} {red : QMat (n+2) → Step (n+2)} {fee : QMat (n+2) → ℕ}
    (h : ∀ H, r H = (red H, fee H)) (G : QMat (n+3)) (f : ℕ) (x : Step (n+3)) :
    loop r G f x = (Kannan.improve red G f x, loopWork red fee G f x) := by
  induction f generalizing x with
  | zero => rfl
  | succ f ih =>
    rw [loop, Kannan.improve, loopWork, tail_eq h]
    simp only [ih]
    split
    · rfl
    · rfl

def finish (r : Reduction (n+2)) (G : QMat (n+3)) (x : Step (n+3)) : Step (n+3) × ℕ :=
  let H := change G x.matrix
  let z := MeasuredShortest.search H
  if z.1 = GramShortest.first (n+3) then (x, z.2) else
    let M := tabulate (x.matrix * PrimitiveColumn.extend z.1)
    let L := RationalLLL.lll (change G M)
    let a := tail r G (save (M*L) x.finished)
    (a.1, a.2 + z.2)

theorem finish_eq {r : Reduction (n+2)} {red : QMat (n+2) → Step (n+2)} {fee : QMat (n+2) → ℕ}
    (h : ∀ H, r H = (red H, fee H)) (G : QMat (n+3)) (x : Step (n+3)) :
    finish r G x = (Kannan.finish red G x, lastWork fee G x + QuasiNodes.nodes (change G x.matrix)) := by
  simp only [finish, MeasuredShortest.search_eq, Kannan.finish, lastWork,
    tail_eq h, Kannan.save_matrix]
  split
  · rw [Nat.zero_add]
  · rfl

def reduce : (n : ℕ) → Reduction n
  | 0, _ => (save 1 true, 1)
  | 1, _ => (save 1 true, 1)
  | 2, G => (save (RationalLLL.gauss G) true, 1)
  | n+3, G =>
    let r := reduce (n+2)
    let x := save (RationalLLL.lll G) true
    let y := loop r G (4*(n+3)+4) x
    let a := finish r G y.1
    (a.1, 1 + y.2 + a.2)

theorem reduce_eq : ∀ (n : ℕ) (G : QMat n), reduce n G = (Kannan.reduce n G, cost n G)
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | n+3, G => by
    have ih := reduce_eq (n+2)
    rw [reduce, Kannan.reduce, cost]
    simp only [loop_eq ih, finish_eq ih, Nat.add_assoc]

end DLog.MeasuredReduction
