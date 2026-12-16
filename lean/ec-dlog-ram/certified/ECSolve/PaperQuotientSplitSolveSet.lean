import ECSolve.PaperFineSumSet
import ECSolve.PaperQuotientSplitBounded

/-! A single finite-set call to the compressed evaluator. -/
noncomputable section
namespace ECSolve.FineDigits.Signed.Compress
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula Digits Expand
attribute [local instance] Pullback.colOrder
variable {A M g D Y d n a d₀ : ℕ} (B : Presentation) (w : Word Y d)
    (v : Pullback.Forms n a) (S : Finset (Word n a)) (T : Family.Data (Col a) B.K)
    (c : Edge.Label a → B.Kˣ) (hb : 2 < n) (f : ∀ ε, Shift B T ε)
    (η : Fin (d₀+1) → B.K) (hη : ∀ i, η i ≠ 0)

theorem ordered_branch_set (ε : Degree.Signs a) (hY : Odd Y) (hM : 0 < M) (A g : ℕ) :
    let t := ((T.path ε).main (T.seed ε)).t
    let C := branchBases (T.path ε) (T.seed ε) c
    cut B.K M ((heightSet T c w v S).2 ε) =
      ∑ j : Edge.Step w, ∑ z ∈ S,
        ∑ r : Fin (Edge.quotientCount w j.val) → Choice g,
          entry w j v r M A z (Flatten.mapBases (cut B.K M) C) (cut B.K M t) := by
  intro t C
  have ht := ((T.path ε).main (T.seed ε)).ht
  have hl := path_lam (T.path ε) (T.seed ε) (liftUnits c ∘ Edge.label a)
  have h₀ := Uniqueness.cut_nilpotent t ht M
  have h₁ := Flatten.cut_lam ht C hl M
  rw [branch_set T c w v S hY,sumSet,sum_range]
  simp only [map_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
  rw [← listed_original,listed]
  rw [entry_sum _ _ _ _ h₀ h₁ hM hY,map_mul,map_mul,map_prod,map_prod]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact prod_congr rfl fun i _ => Flatten.cut_ordinarySeries ht C (ordinaryForm w j.val v i z) M
  · exact prod_congr rfl fun i _ => Flatten.cut_quotientSeries ht C _ (quotientForm w j.val v i z) M
  · simp only [Joint.external,map_prod,TateAddition.zp_map,Flatten.mapBases,Function.comp_apply]
    rfl

def branchSet (A M D g : ℕ) (ε : Degree.Signs a) :=
  ∑ j : Edge.Step w, ∑ r : Fin (Edge.quotientCount w j.val) → Choice g,
    let L := Setup.layout (Edge.ordinaryCount w j.val) r
    let l := allLevel A (Setup.dim (Edge.ordinaryCount w j.val) r)
    readOuter B w j r L l M (recoverOuter B w j v r L l hb (f ε).s (f ε).V
      (branchBases (T.path ε) (T.seed ε) c) S M D η hη)

theorem branchSet_eq {ha : 0 < a} {h : Col a → ℕ} (hv : BoundedForms ha h w v)
    (hinj : Function.Injective η) (hd : Enough w n a A M D g d₀)
    (hM : 0 < M) (hA : 0 < A) (hY : Odd Y)
    (hy : Y ≤ (A^2+1)^g) (hc : M ≤ D*((A^2+1)^g)^2) (ε : Degree.Signs a) :
    branchSet B w v S T c hb f η hη A M D g ε =
      cut B.K M ((heightSet T c w v S).2 ε) := by
  rw [ordered_branch_set B w v S T c ε hY hM A g,branchSet]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  dsimp only
  rw [recoverOuter_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinj (hd j r) (f ε).hi hA,
    readOuter_eq_bounded _ _ _ _ _ _ _ _ _ _ _ _ hv hA hY hy hc (f ε).lo,← (f ε).eq]

def outputSet (A M D g : ℕ) (ε : Degree.Signs a) :=
  List.ofFn fun i : Fin (M+1) => PowerSeries.coeff i.val
    (reprSeries M (branchSet B w v S T c hb f η hη A M D g ε))

def solveSet (A D g : ℕ) :=
  let k := order Y d n a
  Degree.System.evaluate (Columns.indices a) k T.y₀ (columns B T (2*k))
    (outputSet B w v S T c hb f η hη A (2*k) D g)

open TraceRead.Dense

theorem solveSet_eq {ha : 0 < a} {h : Col a → ℕ} (hv : BoundedForms ha h w v)
    (ht : T.Positions) (hd : 0 < d) (hinj : Function.Injective η)
    (hen : Enough w n a A (2*order Y d n a) D g d₀)
    (hA : 0 < A) (hY : Odd Y) (hy : Y ≤ (A^2+1)^g)
    (hc : 2*order Y d n a ≤ D*((A^2+1)^g)^2) :
    solveSet B w v S T c hb f η hη A D g = sumSet (Degree.values T.F c) w v S := by
  let M := 2*order Y d n a
  have hM : 0 < M := by unfold M order Degree.exponent; positivity
  have hr (ε : Degree.Signs a) :
      cut B.K M (decode (outputSet B w v S T c hb f η hη A M D g ε) : PowerSeries B.K) =
        cut B.K M ((heightSet T c w v S).2 ε) := by
    rw [← branchSet_eq B w v S T c hb f η hη hv hinj hen hM hA hY hy hc]
    refine Eq.trans ((cut_eq M _ _).mpr ?_) (cut_repr M _)
    intro i hi
    rw [Polynomial.coeff_coe,coeff_getD,outputSet,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
    simp [hi,M]
  exact (Degree.System.evaluate_correct (Degree.colLayout a) T.valid (recoverable_set ht hY hv c S)
    (columns_eq B T _) hr).trans (destination_set T c w v S hY)

end ECSolve.FineDigits.Signed.Compress
