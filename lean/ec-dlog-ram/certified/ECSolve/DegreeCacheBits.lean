import ECSolve.DegreeLayout
import ECSolve.QuotientLinearEvaluate
import ECSolve.BoundsBits
import ECSolve.ColumnsBitsOrder

/-!
# Storing the ordinate and prefix tables in the binary program

Both lists of key and value pairs are computed before entering the
linear solver. The solver is supplied only with lookups in those lists.
-/

namespace ECSolve.Degree.Bits

open TraceCRT.BinaryPT ECSolve.QuotientLinear System

variable {I : Type} {X : I → Tree} {A K : I → Type}
    [∀ i, Pack (A i)] [∀ i, Pack (K i)]

theorem store {s : ∀ i, List (A i)} {f : ∀ i, A i → List (K i)}
    (hs : P X s) (hf : PF X f) : P X (fun i => tabulate (s i) (f i)) := by
  unfold tabulate
  apply hs.map
  intro J Y σ h a _ ha
  exact ha.pair (hf h ha)

variable [∀ i, DecidableEq (A i)] [∀ i, FaithfulPack (A i)]

theorem lookup {t : ∀ i, List (A i × List (K i))} (ht : P X t) :
    PF X (fun i => fetch (t i)) := by
  intro J Y σ h a ha
  exact ((ht.pull h).lookup ha).getD P.nil

variable [∀ i, LayoutOrder (A i)] [∀ i, Fintype (A i)]
    [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
    {k : I → ℕ} {y₀ : ∀ i, A i → K i}
    {U : ∀ i, A i → Bool → List (K i)} {u : ∀ i, (A i → Bool) → List (K i)}

theorem cached (hK : PField X K) (hs : P X (fun i => labels (A i)))
    (hsize : Small X (fun i => 2 ^ (labels (A i)).length))
    (hk : Bounds.Sized X k) (hy : PF X y₀) (hU : PF₂ X U) (hu : PF X u) :
    P X (fun i => System.cached (labels (A i)) (k i) (y₀ i) (U i) (u i)) := by
  have hY : P X (fun i => tabulate (pairs (labels (A i))) (fun p => U i p.1 p.2)) := by
    apply store (hs.product (P.const X [true,false]))
    intro J Y σ g p hp
    exact hU g hp.fst hp.snd
  have hv := store (hs.branchList hsize) hu
  apply (hY.pair hv).withValue
  intro Y g htab
  refine (hK.pull g).systemEvaluate (A := A) (hs.pull g) (hsize.pull g)
    (hk.program.pull g) (hk.small.pull g) (hy.pull g) ?_ (lookup htab.snd)
  intro J Z σ h i b hi hb
  exact lookup htab.fst h (hi.pair hb)

end ECSolve.Degree.Bits
