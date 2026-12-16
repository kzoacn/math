import ECSolve.BoundsBits
import ECSolve.NormalizeInputBits
import ECSolve.PrimaryFull

/-!
# Handling all field sizes in a single program

If the interpolation pool is too large, its own polynomial size bound
also bounds the field size. Consequently an elementary exhaustive search
on this branch fits the same scaled program class. The decision to take
this branch is made from the original field size alone.
-/

namespace ECSolve.Bounds
open Primary TraceCRT.BinaryPT Normalize

def finiteScan (D : CurveInput) (m : ℕ) : Answer :=
  let r := (shortOrder D.P m).getD 0
  (r,trial D.P D.Q r 0)

theorem finiteScan_correct {D : CurveInput} {m : ℕ} (hr : Primary.Ready D m) :
    Correct D.P D.Q (finiteScan D m) := by
  unfold finiteScan
  cases hs : shortOrder D.P m with
  | none =>
    have ht := shortOrder_none hs
    exact False.elim (ht m hr.positive ((show m ≤ 12*m+6 by omega).trans
      (le_max_right ..)) hr.base)
  | some r =>
    exact ⟨(shortOrder_some hs).1,trial_valid hs D.Q⟩

theorem finiteScan_eq {D : CurveInput} {m : ℕ} (hr : Primary.Ready D m) :
    finiteScan D m = inputOdd D m := by
  have h := finiteScan_correct hr
  have g := inputOdd_correct D hr.odd hr.cast hr.base
  exact Prod.ext (h.1.trans g.1.symm) (h.2.unique g.2)

variable {I : Type} {X : I → Tree} {D : I → CurveInput} {m : I → ℕ}

theorem scan_program (h : P X D) (hm : P X m) (hs : Small X m) :
    P X (fun i => finiteScan (D i) (m i)) := by
  have hf := InputBits.field (InputBits.presentation h)
  have hw := InputBits.curve h
  have hp := InputBits.base h
  let r := fun i => (shortOrder (D i).P (m i)).getD 0
  have pr : P X r := (Bits.short_program hf hw hp hm hs).getD (P.const X 0)
  have sr : Small X r := by
    apply (Bits.cutoff_small hs).mono
    intro i
    unfold r
    cases h₀ : shortOrder (D i).P (m i) with
    | none => exact Nat.zero_le _
    | some a => exact (shortOrder_some h₀).2.2
  have ht := Bits.trial_program hf hw hp (InputBits.target h) (Bits.point_zero X _) pr sr
  exact pr.pair ht

theorem small_branch (h : P X D) (hm : P X m) (hr : ∀ i, Primary.Ready (D i) (m i))
    (pool : Small X (fun i => tableSize (D i).q))
    (hlt : ∀ i, (D i).q < tableSize (D i).q) :
    P X (fun i => inputOdd (D i) (m i)) := by
  have hq := pool.mono (g := fun i => (D i).q) (fun i => (hlt i).le)
  have hs : Small X m := ((Small.const X 2).mul hq.succ).mono (fun i => (hr i).size)
  exact (scan_program h hm hs).congr fun i => finiteScan_eq (hr i)

/-- A proof of the large case suffices under restriction of the input
index. This rule does not precompute the large table on small fields. -/
theorem fields (h : P X D) (hm : P X m) (hr : ∀ i, Primary.Ready (D i) (m i))
    (pool : Sized X (fun i => tableSize (D i).q))
    (large : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, TraceCRT.BinaryPT.Sub X Y σ →
      (∀ j, tableSize (D (σ j)).q ≤ (D (σ j)).q) →
      P Y (fun j => inputOdd (D (σ j)) (m (σ j)))) :
    P X (fun i => inputOdd (D i) (m i)) := by
  have hp := pool.program.nle (InputBits.order (InputBits.presentation h))
  apply hp.branch
  · exact large (Sub.restrict X _) (fun i => of_decide_eq_true i.2)
  exact small_branch (h.restrict _) (hm.restrict _) (fun i => hr i.1)
    (pool.small.pull (Sub.restrict X _)) (fun i => lt_of_not_ge (of_decide_eq_false i.2))

end ECSolve.Bounds
