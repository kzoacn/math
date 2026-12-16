import ECSolve.PaperGramBuildSearch
import ECSolve.PaperCVPScan

/-! Transfer a single integral reduced cover to rational targets.
Clear only the target denominators at query time. -/
namespace ECSolve.Voronoi.Metric
open ShortBox
variable {r : ℕ} (g : Metric r)

def dilate (n : ℕ) (hn : 0 < n) : Metric r where
  B := (n:ℤ) • g.B
  symm x y := by simp [g.symm x y]
  pos x hx := by
    simpa using mul_pos (by exact_mod_cast hn : (0:ℤ)<n) (g.pos x hx)

theorem dilate_q (n : ℕ) (hn : 0 < n) (x : Vec r) :
    (g.dilate n hn).q x = n * g.q x := by simp [dilate,q]

theorem dilate_cover (n : ℕ) (hn : 0 < n) {S : Finset (Vec r)} (h : g.Covers S) :
    (g.dilate n hn).Covers S := by
  intro x
  obtain ⟨y,hy,hq,he⟩ := h x
  refine ⟨y,hy,?_,he⟩
  rw [dilate_q,dilate_q]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

end ECSolve.Voronoi.Metric

namespace ECSolve.Gaussian.Gram.RatForm
open BinaryEC.Duplication Finset Voronoi Voronoi.Metric
variable {r : ℕ}
local notation "Pt" => ShortBox.Vec r

def denom (c : V r) := ∏ i, (c i).den
theorem denom_pos (c : V r) : 0 < denom c := prod_pos fun _ _ => Rat.den_pos _

def cleared (c : V r) (i : Fin r) : ℤ := ⌊c i * denom c⌋

theorem cleared_eq (c : V r) (i : Fin r) :
    (cleared c i:ℝ) = (c i:ℝ) * denom c := by
  have hd : (c i).den ∣ denom c := dvd_prod_of_mem _ (mem_univ i)
  obtain ⟨n,h⟩ := hd
  unfold cleared
  rw [h,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num,← Int.cast_natCast,
    ← Int.cast_mul,Int.floor_intCast]
  have he : ((c i).num:ℝ) = (c i:ℝ) * (c i).den := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num (c i)).symm
  push_cast
  rw [he,mul_assoc]

def objective (c : V r) : Pt →+ ℤ where
  toFun x := ∑ i, cleared c i * x i
  map_zero' := by simp
  map_add' := by intros; simp [mul_add,sum_add_distrib]

structure Basis (r : ℕ) where
  g : Metric r
  U : ShortBox.Vec r ≃+ ShortBox.Vec r
  scale : ℕ

namespace Basis
variable (B : Basis r) (A : M r) (a : V r)

structure Matches : Prop where
  pos : 0 < B.scale
  form : ∀ x, (B.g.q x : ℝ) = B.scale * sqdist (period A) (embed (B.U x))

def coeff (i : Fin r) := (B.scale:ℚ) * ∑ j, (A i j + A j i) * a j

def target : Pt →+ ℤ := (objective (B.coeff A a)).comp B.U.toAddMonoidHom

def scaled := B.g.dilate _ (denom_pos (B.coeff A a))

theorem target_eq (x : Pt) :
    (B.target A a x:ℝ) = denom (B.coeff A a) * ((B.scale:ℝ) *
      ∑ i, ∑ j, ((A i j:ℝ) + A j i) * a j * embed (B.U x) i) := by
  simp only [target,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,objective,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_sum,Int.cast_mul,cleared_eq,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [coeff,Rat.cast_mul,Rat.cast_sum,Rat.cast_add,Rat.cast_natCast,
    embed,sum_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem expand (x : Vec r) :
    sqdist (period A) (x - vec a) = sqdist (period A) x + sqdist (period A) (vec a)
      - ∑ i, ∑ j, ((A i j:ℝ)+A j i)*a j*x i := by
  have he : (∑ i, ∑ j, (A j i:ℝ)*a j*x i) = ∑ i, ∑ j, (A i j:ℝ)*a i*x j := sum_comm
  simp only [sqdist,period,vec,Complex.mul_I_im,Complex.ratCast_re,Pi.sub_apply,
    sub_mul,mul_sub,add_mul,sum_add_distrib,sum_sub_distrib]
  rw [he]
  simp only [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem cost_eq (h : B.Matches A) (x : Pt) :
    ((B.scaled A a).cost (B.target A a) x : ℝ) =
      (denom (B.coeff A a):ℝ) * B.scale *
      (sqdist (period A) (embed (B.U x)-vec a) - sqdist (period A) (vec a)) := by
  rw [cost,scaled,dilate_q,Int.cast_sub,Int.cast_mul,Int.cast_natCast,h.form,
    target_eq,expand]
  ring

def solve (L : List Pt) :=
  let z := (B.scaled A a).run (B.target A a) L
  (material (B.U z.1),z.2)

theorem solve_nearest (h : B.Matches A) (L : List Pt) (hL : B.g.Covers L.toFinset) :
    Nearest (period A) (vec a) (B.solve A a L).1 := by
  intro y
  have hr := (B.scaled A a).run_spec (B.target A a) L
    (B.g.dilate_cover _ _ hL) (B.U.symm y)
  rw [← Int.cast_le (R := ℝ),B.cost_eq A a h,B.cost_eq A a h,
    B.U.apply_symm_apply] at hr
  have hp : (0:ℝ) < (denom (B.coeff A a):ℝ) * B.scale :=
    mul_pos (by exact_mod_cast denom_pos _) (by exact_mod_cast h.pos)
  simp only [solve,material_eq]
  exact (sub_le_sub_iff_right _).mp ((mul_le_mul_iff_right₀ hp).mp hr)

theorem solve_work (L : List Pt) (hl : L.length ≤ 2 * 2^r) :
    (B.solve A a L).2 ≤ 2*(1+levels (B.target A a) L)*6^r := by
  refine ((B.scaled A a).run_work (B.target A a) L).trans ?_
  have he : 1 + levels (B.target A a) L * 3^r ≤ (1 + levels (B.target A a) L) * 3^r := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_right (one_le_pow₀ (by decide)) _
  refine (Nat.mul_le_mul he hl).trans_eq ?_
  rw [show 6^r = 3^r * 2^r by rw [← mul_pow]; rfl]
  ring

def reducedSolve := B.solve A a (cover limit B.g)

theorem reduced_nearest (h : B.Matches A) (hr : B.g.Reduced) :
    Nearest (period A) (vec a) (B.reducedSolve A a).1 :=
  B.solve_nearest A a h _ (cover_correct limit B.g (B.g.ready_of_reduced hr))

theorem reduced_work : (B.reducedSolve A a).2 ≤
    2*(1+levels (B.target A a) (cover limit B.g))*6^r :=
  B.solve_work A a _ (cover_length _ _)

end Basis

/-- A correct preprocessor can supply the reduced basis in reverse order.
All targets use the same list in that basis. -/
def prepared (basis : M r → Basis r) : CVP r := fun A a =>
  ((basis A).reducedSolve A a).1

theorem prepared_correct (basis : M r → Basis r)
    (hb : ∀ A, PositiveImag (period A) → (basis A).Matches A ∧ (basis A).g.Reduced) :
    CorrectCVP (prepared basis) :=
  fun A ht a => (basis A).reduced_nearest A a (hb A ht).1 (hb A ht).2

end ECSolve.Gaussian.Gram.RatForm
