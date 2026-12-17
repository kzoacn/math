import ECSolve.PaperQuotientSplitNewtonCRT

noncomputable section
namespace ECSolve.FineDigits.Signed.Compress
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula Digits Expand
attribute [local instance] Pullback.colOrder
variable {A M g D Y d n a d₀ : ℕ} (B : Presentation) (w : Word Y d)
    (v : Pullback.Forms n a) (u : Word n a) (T : Family.Data (Col a) B.K)
    (c : Edge.Label a → B.Kˣ) (hb : 2 < n) (f : ∀ ε, Shift B T ε)
    (η : Fin (d₀+1) → B.K) (hη : ∀ i, η i ≠ 0)

def Enough (n a A M D g d₀ : ℕ) :=
  ∀ j : Edge.Step w, ∀ r : Fin (Edge.quotientCount w j.val) → Choice g,
    heightLimit n M a A (Setup.dim (Edge.ordinaryCount w j.val) r) g D ≤ d₀

def branch (A M D g : ℕ) (ε : Degree.Signs a) :=
  ∑ i : Fin a, ∑ j : Edge.Step w,
    ∑ r : Fin (Edge.quotientCount w j.val) → Choice g,
      let L := Setup.layout (Edge.ordinaryCount w j.val) r
      let l := allLevel A (Setup.dim (Edge.ordinaryCount w j.val) r)
      readOuter B w j r L l M (recoverOuter B w j v r L l hb (f ε).s (f ε).V
        (branchBases (T.path ε) (T.seed ε) c) (box u i) M D η hη)

theorem branch_eq {ha : 0 < a} {h : Col a → ℕ} (hv : RepresentsAll ha h w v)
    (hinj : Function.Injective η) (hd : Enough w n a A M D g d₀)
    (hM : 0 < M) (hA : 0 < A) (hY : Odd Y)
    (hy : Y ≤ (A^2+1)^g) (hc : M ≤ D*((A^2+1)^g)^2) (ε : Degree.Signs a) :
    branch B w v u T c hb f η hη A M D g ε =
      cut B.K M ((heightPrefix T c w v u).2 ε) := by
  rw [ordered_branch B w v T c ε u hY hM A g,branch]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  dsimp only
  rw [recoverOuter_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinj (hd j r) (f ε).hi hA,
    readOuter_eq _ _ _ _ _ _ _ _ _ _ _ _ hv hA hY hy hc (f ε).lo,← (f ε).eq]

def outputRows (A M D g : ℕ) (ε : Degree.Signs a) :=
  List.ofFn fun i : Fin (M+1) => PowerSeries.coeff i.val
    (reprSeries M (branch B w v u T c hb f η hη A M D g ε))

def solve (A D g : ℕ) :=
  let k := order Y d n a
  Degree.System.evaluate (Columns.indices a) k T.y₀ (columns B T (2*k))
    (outputRows B w v u T c hb f η hη A (2*k) D g)

theorem solve_eq {ha : 0 < a} {h : Col a → ℕ} (hv : RepresentsAll ha h w v)
    (ht : T.Positions) (hd : 0 < d) (hinj : Function.Injective η)
    (hen : Enough w n a A (2*order Y d n a) D g d₀)
    (hA : 0 < A) (hY : Odd Y) (hy : Y ≤ (A^2+1)^g)
    (hc : 2*order Y d n a ≤ D*((A^2+1)^g)^2) :
    solve B w v u T c hb f η hη A D g = sumBoxes (Degree.values T.F c) w v u := by
  have hM : 0 < 2*order Y d n a := by unfold order Degree.exponent; positivity
  have he : outputRows B w v u T c hb f η hη A (2*order Y d n a) D g =
      rows B T c w v u A (2*order Y d n a) D g := by
    funext ε
    unfold outputRows rows
    apply congrArg List.ofFn
    funext i
    simp only [branchRow,branch_eq B w v u T c hb f η hη hv hinj hen hM hA hY hy hc,
      branchJet_eq B T c ε w v u hY hM hA hy hc]
  simp only [solve,he]
  exact evaluate_eq B T c w v u ht hY hd hv hA hy hc

end ECSolve.FineDigits.Signed.Compress
