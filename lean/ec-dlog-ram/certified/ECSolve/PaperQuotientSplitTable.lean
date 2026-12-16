import ECSolve.PaperQuotientSplitBatch

noncomputable section
namespace ECSolve.FineDigits.Signed
open ECIdentity Primary ShortBox Teich Finset Uniqueness Newton.Formula Digits Expand
attribute [local instance] Pullback.colOrder
variable {A M g D Y d n a : ℕ} (B : Presentation) (w : Word Y d)
    (v : Pullback.Forms n a) (u : Word n a) (T : Family.Data (Col a) B.K)
    (c : Edge.Label a → B.Kˣ)

abbrev Tables (a A M D g : ℕ) :=
  Degree.Signs a → Fin a → (j : Edge.Step w) →
  (r : Fin (Edge.quotientCount w j.val) → Choice g) →
    Data r (Expand.mult w j) (Setup.layout (Edge.ordinaryCount w j.val) r)
      (allLevel A _) M D

def TableOK (X : Tables w a A M D g) (hb : 2 < n) : Prop :=
  ∀ ε i j r, represents B w j v r _ _ (X ε i j r) hb (box u i)
    (branchBases (T.path ε) (T.seed ε) c) ((T.path ε).main (T.seed ε)).t

def tableJet (X : Tables w a A M D g) (ε : Degree.Signs a) :=
  ∑ i : Fin a, ∑ j : Edge.Step w,
    ∑ r : Fin (Edge.quotientCount w j.val) → Choice g,
      result r (Expand.mult w j) (Setup.layout (Edge.ordinaryCount w j.val) r) B
        (allLevel A _) (X ε i j r)

theorem tableJet_eq (X : Tables w a A M D g) (hb : 2 < n)
    {ha : 0 < a} {h : Col a → ℕ} (hv : RepresentsAll ha h w v)
    (hM : 0 < M) (hA : 0 < A) (hY : Odd Y)
    (hy : Y ≤ (A^2+1)^g) (hc : M ≤ D*((A^2+1)^g)^2)
    (hX : TableOK B w v u T c X hb) (ε : Degree.Signs a) :
    tableJet B w X ε = cut B.K M ((heightPrefix T c w v u).2 ε) := by
  rw [ordered_branch B w v T c ε u hY hM A g,tableJet]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  exact batch_grid B w j v r _ _ (X ε i j r) hb hv _ _ _
    ((T.path ε).main (T.seed ε)).ht hA hY hy hc (hX ε i j r)

def tableRows (X : Tables w a A M D g) (ε : Degree.Signs a) :=
  List.ofFn fun i : Fin (M+1) => PowerSeries.coeff i.val (reprSeries M (tableJet B w X ε))

def fromTables (r : ℕ) (X : Tables w a A (2*r) D g) :=
  Degree.System.evaluate (Columns.indices a) r T.y₀ (columns B T (2*r))
    (tableRows B w X)

theorem fromTables_eq (X : Tables w a A (2*order Y d n a) D g) (hb : 2 < n)
    {ha : 0 < a} {h : Col a → ℕ} (hv : RepresentsAll ha h w v)
    (ht : T.Positions) (hd : 0 < d) (hA : 0 < A) (hY : Odd Y)
    (hy : Y ≤ (A^2+1)^g) (hc : 2*order Y d n a ≤ D*((A^2+1)^g)^2)
    (hX : TableOK B w v u T c X hb) :
    fromTables B w T (order Y d n a) X = sumBoxes (Degree.values T.F c) w v u := by
  have hM : 0 < 2*order Y d n a := by unfold order Degree.exponent; positivity
  have he : tableRows B w X = rows B T c w v u A (2*order Y d n a) D g := by
    funext ε
    unfold tableRows rows
    apply congrArg List.ofFn
    funext i
    simp only [branchRow,tableJet_eq B w v u T c X hb hv hM hA hY hy hc hX,
      branchJet_eq B T c ε w v u hY hM hA hy hc]
  rw [fromTables,he]
  exact evaluate_eq B T c w v u ht hY hd hv hA hy hc

end ECSolve.FineDigits.Signed
