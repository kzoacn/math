import ECSolve.QuotientLinearStore
import ECSolve.ProjectProgram
import ECSolve.DegreeSolve

/-!
# A polynomial program for numerator and denominator recovery

The program stores the computed solution before reading its numerator
coordinates. Its arithmetic and matrix data use the same field encoding.
-/

namespace ECSolve.TraceCRT.BinaryPT.PField

open ECSolve.QuotientLinear ECSolve.Degree.System

variable {I : Type} {X : I → Tree} {A K : I → Type}
    [∀ i, LayoutOrder (A i)] [∀ i, Pack (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, FaithfulPack (A i)] [∀ i, Fintype (A i)]
    [∀ i, Pack (K i)] [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
    {k : I → ℕ} {y₀ : ∀ i, A i → K i}
    {U : ∀ i, A i → Bool → List (K i)} {u : ∀ i, (A i → Bool) → List (K i)}

theorem systemEvaluate (hK : PField X K) (hs : P X (fun i => labels (A i)))
    (hsize : Small X (fun i => 2 ^ (labels (A i)).length))
    (hk : P X k) (hks : Small X k)
    (hy : PF X y₀) (hU : PF₂ X U) (hu : PF X u) :
    P X (fun i => evaluate (labels (A i)) (k i) (y₀ i) (U i) (u i)) := by
  let M := fun i (r : Row (A i) (k i)) (c : Col (A i) (k i)) =>
    (Project.entry (labels (A i)) (y₀ i) (U i) (u i) r c).val
  have hM : PF₂ X M := hK.systemEntry hk hks hy hU hu
  have hr := hK.systemResult (M := M) hs hsize hk hks hM
  apply hr.withValue
  intro Y f hx
  have h := hK.pull f
  exact h.systemRead (y₀ := y₀) (hs.pull f) (hsize.pull f) (hk.pull f) (hks.pull f)
    (hy.pull f) (h.readColumn hx)

end ECSolve.TraceCRT.BinaryPT.PField
