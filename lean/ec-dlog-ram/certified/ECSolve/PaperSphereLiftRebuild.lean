import ECSolve.PaperSphereLiftInterpolate
import ECSolve.PaperSphereOuterSample

namespace ECSolve.ShortBox.Teich.RAM
open Primary Polynomial Finset TraceRead ECIdentity Reassembly Lifted
open FineDigits.Newton.Formula.Setup
variable (B : Presentation) (N : ℕ) {d : ℕ}

theorem poly_coeff (m : ℕ) (x : Word) (i : ℕ) :
    (polyAt m x).coeff i = if i < m then x i else 0 := by
  simp [polyAt]

theorem project_coeff (D : ℕ) (S : Finset ℕ) (v : ∀ ℓ, ZMod ℓ → ZMod ℓ) (x : Word)
    (hx : ∀ i, i ≤ D → x i = (Teich.interpolate D S v).coeff i) :
    value B N (project B (precision B N) (D+1) x) =
      proj B N (Teich.interpolate D S v) := by
  rw [project_eq]
  apply congrArg
  ext i
  rw [poly_coeff]
  split
  next h => exact hx i (by omega)
  next h => simp [Teich.interpolate,show ¬i < D+1 from h]

/-- Each divided-difference row computes the differences once, then
forms the next coefficient vector by multiplication by a linear factor.
The factor allowance includes the geometric series and three lifts. -/
def interpolationWork (r p l d cap : ℕ) :=
  32*scalarWork r p l 0 0*(d+1)*(d+cap+1)

def projectionWork (r D : ℕ) := 128*(r+1)^2*(D+1)

def rebuild (nodes : Fin (d+1) → B.K) (D cap : ℕ) (x : Fin (d+1) → Word) :=
  let z := parameters B N
  let h := B.degree * ord B.p N N.log2
  let v := tab fun i =>
    (⟨project B z.1 (D+1) (x i),projectionWork B.degree D⟩ : Run _)
  let u := divided B z.1 z.2 h cap nodes v.val
  (⟨u,parameterWork B.degree N.log2 + v.cost +
    interpolationWork B.degree B.p.log2 N.log2 d cap⟩ : Run _)

theorem rebuild_eq (hn : 0 < N) (nodes : Fin (d+1) → B.K) (D cap : ℕ)
    (x : Fin (d+1) → Word) (S : Finset ℕ) (v : Fin (d+1) → ∀ ℓ, ZMod ℓ → ZMod ℓ)
    (hx : ∀ j i, i ≤ D → x j i = (Teich.interpolate D S (v j)).coeff i)
    (k : ℕ) (hk : k < cap) :
    value B N (rebuild B N nodes D cap x).val[k] =
      (interpolateAt B N nodes (fun j => proj B N (Teich.interpolate D S (v j)))).coeff k := by
  simp only [rebuild,parameters_eq B N hn,ord_eq B N hn,min_eq_right (valuation_bound B N hn),
    tab_val]
  exact divided_eq B N cap nodes _ _ (fun i => project_coeff B N D S (v i) (x i) (hx i)) k hk

theorem rebuild_cost (nodes : Fin (d+1) → B.K) (D cap : ℕ) (x : Fin (d+1) → Word) :
    (rebuild B N nodes D cap x).cost ≤
      parameterWork B.degree N.log2 + tariff (d+1) (projectionWork B.degree D) +
        interpolationWork B.degree B.p.log2 N.log2 d cap :=
  by
    unfold rebuild
    dsimp only
    refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _
    exact tab_cost _ (fun _ => le_rfl)

end ECSolve.ShortBox.Teich.RAM
