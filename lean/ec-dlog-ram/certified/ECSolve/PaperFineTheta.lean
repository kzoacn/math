import ECSolve.PaperFineList
import ECSolve.ExpandPrefix

/-! Mixed-radix path expansion before introducing any shifts. -/
noncomputable section
namespace ECSolve.FineDigits
open ECIdentity Digits Finset Joint Expand
open ECIdentity.Uniqueness (cut)
attribute [local instance] Pullback.colOrder
variable {K : Type*} [Field K] {B a Y d : ℕ}
    (T : Family.Data (Col a) K) (c : Edge.Label a → Kˣ) (ε : Degree.Signs a)
    (w : Word Y d) (v : Pullback.Forms B a) (u : Word B a)

def thetaSum (M : ℕ) :=
  let t := ((T.path ε).main (T.seed ε)).t
  let A := branchBases (T.path ε) (T.seed ε) c
  ∑ l : Fin a, ∑ j : Edge.Step w, ∑ s : Joint.Mode (Edge.quotientCount w j.val),
    ∑ p ∈ jointBox M (Edge.ordinaryCount w j.val) (Edge.multiplier w j.val) s (box u l),
      jointTerm t A (Edge.multiplier w j.val) (ordinaryForm w j.val v)
        (quotientForm w j.val v) (externalForm w j.val v 0) s p

theorem cut_theta (M : ℕ) :
    cut K M (ringBoxes (Degree.pathData T c ε) w v u) =
      cut K M (thetaSum T c ε w v u M) := by
  let P := T.path ε
  let h := T.seed ε
  let t := (P.main h).t
  let A := branchBases P h c
  have ht := (P.main h).ht
  have hl := path_lam P h (liftUnits c ∘ Edge.label a)
  rw [← prefixList_original, prefixList, thetaSum]
  simp only [map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_sum]
  change cut K M (Flatten.weightedSeries t A (Edge.multiplier w j.val)
    (ordinaryForm w j.val v) (quotientForm w j.val v) (externalForm w j.val v 0) u l) = _
  rw [Flatten.cut_weightedSeries ht,Flatten.weighted,
    joint_expansion _ _ (Flatten.cut_lam ht A hl M)]
  simp only [Flatten.map_jointTerm]
  rfl

theorem branch_cut (hY : Odd Y) (M : ℕ) :
    cut K M ((heightPrefix T c w v u).2 ε) = cut K M (thetaSum T c ε w v u M) := by
  rw [branch T c w hY,cut_theta]

end ECSolve.FineDigits
