import ECSolve.FamilyPath
import ECSolve.ProjectDefs

/-!
# One frame containing the destination and every branch

The Ward identity is imposed coordinatewise. The equation and the two
adjacent marked values are also proved coordinatewise, as the product
ring is usually not an integral domain.
-/

noncomputable section
namespace ECSolve.Family

open Chart ECIdentity.Uniqueness Height

/-- A common line together with its endpoint value. -/
def mix (ι : Type*) {K : Type*} [Field K] (a b : K) : Project.Ring ι K :=
  (b, fun _ => line a b)

namespace Data
variable {ι K : Type*} [Field K] [LinearOrder ι] (D : Data ι K)

def X (i : ι) : Project.Ring ι K := mix ι (D.x₀ i) (D.x i)

variable [Fintype ι]

def vars := Project.vars D.y₀ D.Y

def W (v : ι → ℤ) : Project.Ring ι K :=
  (D.F.W v, fun ε => (D.path ε).net (D.seed ε) v)

def frame : Frame (ι → ℤ) (Project.Ring ι K) where
  W := D.W
  e := axis D.o
  a := mix ι (a₀ (D.z D.o)) D.F.a
  r := mix ι (r₀ (D.z D.o)) D.F.r
  s := mix ι (s₀ (D.z D.o)) D.F.s
  ha h := D.F.ha (congrArg Prod.fst h)
  hs h := D.F.hs (congrArg Prod.fst h)
  law p q r s := Prod.ext (D.F.law p q r s)
    (funext fun ε => ((D.path ε).frame (D.seed ε)).law p q r s)
  origin := Prod.ext D.F.origin (funext fun ε => ((D.path ε).frame (D.seed ε)).origin)
  odd v := Prod.ext (D.F.odd v) (funext fun ε => ((D.path ε).frame (D.seed ε)).odd v)
  one := by
    refine Prod.ext ?_ (funext fun ε => ((D.path ε).frame (D.seed ε)).one)
    exact D.anchor ▸ D.F.one
  two := by
    refine Prod.ext ?_ (funext fun ε => ((D.path ε).frame (D.seed ε)).two)
    exact D.anchor ▸ D.F.two
  three := by
    refine Prod.ext ?_ (funext fun ε => ((D.path ε).frame (D.seed ε)).three)
    exact D.anchor ▸ D.F.three
  four := by
    refine Prod.ext ?_ (funext fun ε => ((D.path ε).frame (D.seed ε)).four)
    exact D.anchor ▸ D.F.four

theorem frame_e : D.frame.e = axis D.o := rfl

theorem frame_W (v : ι → ℤ) :
    D.frame.W v = (D.F.W v, fun ε => (D.path ε).net (D.seed ε) v) := rfl

theorem frame_X (i : ι) : D.frame.X (axis i) = D.X i := by
  refine Prod.ext ?_ (funext fun ε => (D.path ε).abscissa (D.seed ε) i)
  change -(D.F.W (axis i + axis D.o) * D.F.W (axis i - axis D.o)) = D.x i
  by_cases hi : i = D.o
  · rw [hi,sub_self,D.F.origin,mul_zero,neg_zero,D.x0]
  rw [← D.anchor]
  exact (D.mark hi).2.2.1

theorem marked {i : ι} (hi : i ≠ D.o) :
    D.frame.Mark (axis i) (D.X i) (D.vars.y i) := by
  refine ⟨Prod.ext (D.mark hi).1 (funext fun ε => (D.mark_branch ε hi).1),
    Prod.ext ?_ (funext fun ε => (D.mark_branch ε hi).2.1),D.frame_X i,
    Prod.ext ?_ (funext fun ε => (D.mark_branch ε hi).2.2.2)⟩
  · change D.F.W (axis i + axis D.o) = 1
    rw [← D.anchor]
    exact (D.mark hi).2.1
  change D.F.W (axis i+axis D.o+axis D.o) * D.F.W (axis i-axis D.o)^2 = D.F.a * D.y₀ i
  rw [← D.anchor,y₀,if_neg hi]
  exact (D.mark hi).2.2.2

theorem minus_two {i : ι} (hi : i ≠ D.o) :
    D.frame.W (axis i-D.frame.e-D.frame.e) =
      D.frame.a * (-D.vars.y i-D.frame.r*D.X i-D.frame.a) := by
  refine Prod.ext ?_ (funext fun ε => (D.mark_branch ε hi).minus_two)
  change D.F.W (axis i-axis D.o-axis D.o) = D.F.a * (-D.y₀ i-D.F.r*D.x i-D.F.a)
  rw [← D.anchor,y₀,if_neg hi]
  exact (D.mark hi).minus_two

theorem doubled {i : ι} (hi : i ≠ D.o) :
    D.frame.W (axis i+axis i) = 2*D.vars.y i + D.frame.r*D.X i + D.frame.a := by
  refine Prod.ext ?_ (funext fun ε => (D.mark_branch ε hi).doubled)
  change D.F.W (axis i+axis i) = 2*D.y₀ i + D.F.r*D.x i + D.F.a
  rw [y₀,if_neg hi]
  exact (D.mark hi).doubled

theorem equation {i : ι} (hi : i ≠ D.o) :
    cubic D.frame.a D.frame.r D.frame.s (D.X i) (D.vars.y i) = 0 := by
  refine Prod.ext ?_ (funext fun ε => (D.mark_branch ε hi).equation)
  change cubic D.F.a D.F.r D.F.s (D.x i) (D.y₀ i) = 0
  rw [y₀,if_neg hi]
  exact (D.mark hi).equation

theorem poly_mix (a b : K) : Poly D.vars 1 (mix ι a b) := by
  have he : mix ι a b = D.vars.C a + D.vars.t * D.vars.C (b-a) := by
    refine Prod.ext ?_ (funext fun _ => rfl)
    change b = a + 1 * (b-a)
    ring
  rw [he]
  exact ((Poly.const a).mono (Nat.zero_le _)).add (Poly.param.mul_const (Poly.const _))

theorem poly_a : Poly D.vars 1 D.frame.a := D.poly_mix _ _
theorem poly_r : Poly D.vars 1 D.frame.r := D.poly_mix _ _
theorem poly_s : Poly D.vars 1 D.frame.s := D.poly_mix _ _
theorem poly_x (i : ι) : Poly D.vars 1 (D.X i) := D.poly_mix _ _

end Data
end ECSolve.Family
