import ECSolve.PaperCVPHeight
import ECSolve.PaperCVPExample

/-! Reduced integral geometry for the executable Gram evaluator.
The operational counter measures list entries visited by the level
and ratio scans, and prefix candidate comparisons. -/
namespace ECSolve.Gaussian.Gram.RatForm
open BinaryEC.Duplication Finset Voronoi Voronoi.Metric
variable {r : ℕ}
local notation "Pt" => ShortBox.Vec r

namespace Basis
variable (B : Basis r) (A : M r) (a : V r)

def coeffBits := Nat.clog 2 (∑ i, (cleared (B.coeff A a) i).natAbs)

theorem coord_bound (ht : PositiveImag (period A)) (hb : B.Matches A)
    {H : ℕ} (hc : B.g.Cube H) {x : Pt} (hx : x ∈ B.g.prepare.1) (i : Fin r) :
    |B.U x i| ≤ 2^(bound A+H) := by
  have hu : sqdist (period A) (embed (B.U x)) ≤ (2:ℝ)^H := by
    refine (le_mul_of_one_le_left (ht.nonneg _) (by exact_mod_cast hb.pos :
      (1:ℝ) ≤ B.scale)).trans ?_
    rw [← hb.form]
    exact_mod_cast B.g.prepare_cube hc x hx
  have hh : (embed (B.U x) i)^2 ≤ (2:ℝ)^(bound A+H) := by
    rw [pow_add]
    exact (single_le_sum (f := fun j => (embed (B.U x) j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans
        ((bound_spec A ht _).trans (mul_le_mul_of_nonneg_left hu (by positivity)))
  have he : B.U x i ^ 2 ≤ (2:ℤ)^(bound A+H) := by unfold embed at hh; exact_mod_cast hh
  by_cases hz : B.U x i = 0
  · rw [hz,abs_zero]; positivity
  refine le_trans ?_ he
  rw [← sq_abs,sq]
  exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hz)

theorem query_height (ht : PositiveImag (period A)) (hb : B.Matches A)
    {H : ℕ} (hc : B.g.Cube H) :
    levels (B.target A a) B.g.prepare.1 ≤ B.coeffBits A a + (bound A+H) := by
  apply Nat.clog_le_of_le_pow
  refine Finset.sup_le fun x hx => Int.toNat_le.mpr ?_
  push_cast
  let c := B.coeff A a
  have hsum : (∑ i, |cleared c i|) ≤ (2:ℤ)^(B.coeffBits A a) := by
    have hh : (∑ i, (cleared c i).natAbs) ≤ 2^(B.coeffBits A a) :=
      Nat.le_pow_clog (by decide) _
    simpa using (Int.ofNat_le.mpr hh)
  rw [pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (by positivity))
  rw [sum_mul]
  change (∑ i, cleared c i * B.U x i) ≤ _
  refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (B.coord_bound A ht hb hc (List.mem_toFinset.mp hx) i)
    (abs_nonneg _)

/-- Partially applying this function to a basis and form builds one
cover shared between any number of rational targets. -/
def cacheSolve : V r → Pt × ℕ :=
  let z := B.g.prepare
  fun y => B.solve A y z.1

theorem nearest_cache (hb : B.Matches A) (hr : B.g.Reduced) :
    Nearest (period A) (vec a) (B.cacheSolve A a).1 :=
  B.solve_nearest A a hb _ (B.g.prepare_correct hr)

theorem cache_work (ht : PositiveImag (period A)) (hb : B.Matches A)
    {H : ℕ} (hc : B.g.Cube H) :
    (B.cacheSolve A a).2 ≤ 2*(1+(B.coeffBits A a + (bound A+H)))*6^r :=
  visits _ _ _ B.g.prepare_length (B.query_height A a ht hb hc)

def measured :=
  let z := B.g.prepare
  let t := B.solve A a z.1
  (t.1,z.2+t.2)

theorem work (ht : PositiveImag (period A)) (hb : B.Matches A) {H : ℕ} (hc : B.g.Cube H) :
    (B.measured A a).2 ≤ 12*(1+(H+r+2))*24^r + 2*(1+(B.coeffBits A a + (bound A+H)))*6^r :=
  Nat.add_le_add (B.g.prep_cube_work hc) (B.cache_work A a ht hb hc)

end Basis

def fast (basis : M r → Basis r) : CVP r := fun A =>
  let worker := (basis A).cacheSolve A
  fun a => (worker a).1

theorem fast_correct (basis : M r → Basis r)
    (hb : ∀ A, PositiveImag (period A) → (basis A).Matches A ∧ (basis A).g.Reduced) :
    CorrectCVP (fast basis) :=
  fun A ht a => (basis A).nearest_cache A a (hb A ht).1 (hb A ht).2

theorem fast_evaluate_error (basis : M (r+r) → Basis (r+r))
    (hb : ∀ A, PositiveImag (period A) → (basis A).Matches A ∧ (basis A).g.Reduced)
    (X : Data r) (m : ℕ) (ht : PositiveImag X.view.τ)
    (hs : ∀ i j, X.C i j = X.C j i) :
    ‖toC (evaluateWith (fast basis) X m) - X.view.value‖ ≤ 1/(2:ℝ)^m :=
  evaluateWith_error (fast_correct basis hb) X m ht hs

namespace Example
open ECSolve.Voronoi.Example

def matrix : M 2 := ![![2,1],![1,1]]
def basis : Basis 2 := ⟨Voronoi.Example.shear,AddEquiv.refl _,1⟩

theorem matches_form : basis.Matches matrix := by
  refine ⟨by decide,fun x => ?_⟩
  simp [basis,Voronoi.Example.shear,Metric.q,form,period,matrix,sqdist,embed,Fin.sum_univ_two]
  ring

def target : V 2 := ![21/4,-15/2]

theorem example_nearest :
    Nearest (period matrix) (vec target) (basis.cacheSolve matrix target).1 :=
  basis.nearest_cache matrix target matches_form reduced

#guard (let z := basis.measured matrix target
        (z.1 0, z.1 1)) == ((5:ℤ),(-7:ℤ))

end Example
end ECSolve.Gaussian.Gram.RatForm
