import ECSolve.PaperQuotientSplitNewton

noncomputable section
namespace ECSolve.FineDigits.Signed.Compress
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula Digits
attribute [local instance] Pullback.colOrder
variable {A M g m D Y d n a : ℕ}
    (B : Presentation) (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms n a)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)

def limit (n A m D : ℕ) := max n (max (cutoff A m).sqrt (radius A m D).sqrt)

theorem nonneg (hb : 2 < n) (z : Word n a) (p : Grid.Point m (2*g))
    (hg : multiplier r (Expand.mult w j) L A M p ≠ 0) :
    0 ≤ (gridVector w j v r L A hb (residue p) none).value (assignment z p) := by
  rw [gridVector,offset_eq,explicit,value,all_degree_eq,totalDegree]
  obtain ⟨_,hp⟩ := grid_eval r L A (gridLabels a m (2*g)) p _ (assignment_grid z p)
  apply add_nonneg (sum_nonneg (fun i _ => (PowerBudget.choose_bound _).1))
  apply sum_nonneg
  intro i _
  have h : (gate (A^2+1) M (Expand.mult w j i) (r i)
      (((pack L).symm (output A (levels L r) p)).2 i) : ℤ) ≠ 0 :=
    fun he => hg (prod_eq_zero (mem_univ i) he)
  exact piece_nonneg (by positivity) M _ _ _ _ _
    (hp i).1 (hp i).2.1 (hp i).2.2.1 h

variable (l : Level A m)
local notation "N₁" => Free.mass l (2*g) (levels L r)

def poly (M D : ℕ) (hb : 2 < n) (s : ℕ) (V : (PowerSeries B.K)ˣ)
    (C : Inputs (PowerSeries B.K) a) (z : Word n a) (p : Grid.Point m (2*g)) :=
  vector B N₁ M (limit n A m D) s V (lifted B N₁ M C)
    (gridVector w j v r L A hb (residue p)) (assignment z p)

theorem poly_eq (hb : 2 < n) (s : ℕ) (V : (PowerSeries B.K)ˣ)
    (C : Inputs (PowerSeries B.K) a) (z : Word n a)
    (p : Grid.Point m (2*g)) (hp : p ∈ points r L A D)
    (hg : multiplier r (Expand.mult w j) L A M p ≠ 0) (i : Fin (M+1)) :
    proj B N₁ ((poly B w j v r L l M D hb s V C z p).coeff i.val) =
      jetCoeff B i (signedValue (lifted B N₁ M C)
        (cut _ M (series B N₁ (PowerSeries.X^s * V.val)))
        (gridVector w j v r L A hb (residue p)) (assignment z p)) := by
  rw [project_coeff,poly,limit,vector_eq B _ _ _ _ _ _ (gridVector_poly _ _ _ _ _ _ _ _)
    _ (assignment_bound z p (le_max_left _ _) (fun i => (Free.coord_bound hp i).trans
      (le_max_right _ _))) (nonneg w j v r L hb z p hg)]

end ECSolve.FineDigits.Signed.Compress
