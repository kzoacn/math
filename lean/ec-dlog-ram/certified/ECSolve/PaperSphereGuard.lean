import ECSolve.PaperSphereComplete

namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT StackVM
open Signed.Compress Finset

/-- Both capacity tests depend only on the characteristic and field order. -/
def capacityTest (p q : ℕ) : Bool :=
  let n := bitSpan q
  let d := dimension n
  let B := Admissible.grouped (selector p) n
  let R := Admissible.base (selector p) n
  let g := ceilQuot (ceilSqrt n) d
  let a := g*d
  let s := alphabet R a
  let M := 2*order B d s a
  let D := 2*((Degree.netBudget s a+1)*(5*d))
  let deg := (range (7*d+1)).sup fun m => heightLimit s M a (baseA (selector p) n) m g D
  decide (TightDegree.poolSize B d ≤ q ∧ deg+1 < q)

theorem capacityTest_eq (T : CurveInput) :
    decide (ready T) = capacityTest T.presentation.p T.q := by
  apply Bool.eq_iff_iff.mpr
  unfold capacityTest
  dsimp only
  rw [decide_eq_true_eq,decide_eq_true_eq,ready,room,fits,oddInput_q]
  rfl

private theorem lookup_program {I : Type} {X : I → Tree} {x : I → ℕ} (hx : P X x)
    (f : ℕ → I → Bool) (hf : ∀ j, P X (f j)) (m : ℕ) :
    P X (fun i => if x i < m then f (x i) i else true) := by
  induction m with
  | zero => simpa using P.const X true
  | succ m ih =>
    apply ((hx.eq (P.const X m)).ite (hf m) ih).congr
    intro i
    by_cases he : x i = m
    · simp [he]
    · simp [he,show (x i < m+1) = (x i < m) by apply propext; omega]

/-- One fixed finite table suffices for the guard because beyond the
capacity threshold every instance takes the fast branch. -/
theorem guard_program : P CurveInput.word (fun T => decide (ready T)) := by
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.1 eventually_ready
  have h := InputBits.presentation InputBits.input
  have hp := InputBits.prime h
  have hq := InputBits.order h
  let f := fun q (T : CurveInput) => if T.presentation.p < m then
    capacityTest T.presentation.p q else true
  have hf (q : ℕ) : P CurveInput.word (f q) :=
    lookup_program hp (fun p _ => capacityTest p q) (fun _ => P.const _ _) m
  apply (lookup_program hq f hf m).congr
  intro T
  by_cases he : T.q < m
  · have hs := T.presentation.p_le_q.trans_lt he
    exact (ite_eq_left he).trans ((ite_eq_left hs).trans (capacityTest_eq T).symm)
  · exact (ite_eq_right he).trans (decide_eq_true (hm T.q (by omega) T rfl)).symm

end ECSolve.FineDigits.Sphere
