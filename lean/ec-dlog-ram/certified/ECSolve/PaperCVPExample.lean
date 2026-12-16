import ECSolve.PaperRounding

/-! A sheared lattice with squared norm x₀² + (x₀+x₁)². -/
namespace ECSolve.Voronoi.Example
open ShortBox Metric

def form (x y : Vec 2) := x 0*y 0 + (x 0+x 1)*(y 0+y 1)

def shear : Metric 2 where
  B := {
    toFun x := {
      toFun := form x
      map_zero' := by simp [form]
      map_add' y z := by simp [form]; ring }
    map_zero' := by ext; simp [form]
    map_add' x y := by ext; simp [form]; ring }
  symm x y := by change form x y = form y x; unfold form; ring
  pos x hx := by
    change 0 < form x x
    by_contra! h
    unfold form at h
    have h₀ : x 0 = 0 := by nlinarith [sq_nonneg (x 0+x 1)]
    have h₁ : x 1 = 0 := by rw [h₀] at h; nlinarith
    apply hx
    funext i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> assumption

theorem reduced : shear.Reduced := by
  rw [Reduced, Reduced]
  refine ⟨⟨1,1,by norm_num,by norm_num,fun k => ?_⟩,
    ⟨1,1,by norm_num,by norm_num,fun k => ?_⟩,trivial⟩
  · refine Tri.step (d' := 1) (-(k:ℚ)) (by norm_num) (by norm_num) (fun t => ?_)
    convert Tri.nil 1 (by norm_num) using 1
    funext x
    change ((k*k+(k+t)*(k+t):ℤ):ℚ) - 1*(k:ℚ)^2 - 1*((t:ℚ) - -(k:ℚ))^2 = 0
    push_cast
    ring
  · convert Tri.nil 1 (by norm_num) using 1
    funext x
    change ((0*0+(0+k)*(0+k):ℤ):ℚ) - 1*(k:ℚ)^2 = 0
    push_cast
    ring

def objective : Vec 2 →+ ℤ where
  toFun x := 6*x 0 - 4*x 1
  map_zero' := by simp
  map_add' x y := by simp; ring

theorem optimal : ∀ y,
    shear.cost objective (shear.nearest limit objective) ≤ shear.cost objective y :=
  shear.nearest_reduced reduced objective

-- Completing the square gives (x₀-5)² + (x₀+x₁+2)² - 29.
#guard (let v := shear.nearest limit objective
        (v 0, v 1, shear.cost objective v, (cover limit shear).length, calls 2)) ==
        ((5:ℤ), (-7:ℤ), (-29:ℤ), 8, 46)

end ECSolve.Voronoi.Example
