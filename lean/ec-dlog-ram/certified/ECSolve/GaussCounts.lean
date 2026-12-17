import ECSolve.GaussSolve
import ECSolve.IntegralBits

/-!
# Integer bounds on the reported counts

The counters cover Kannan recursive calls and internal shortest-vector
nodes, outer ellipsoid visits, and complete sites. Each complete site
uses one tensor grid. These counts do not themselves price the integer
operations in the arithmetic subroutines.
-/

namespace ECSolve.Gauss
open ECSolve.Scalar BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson
open BinaryEC.Smoothing (Plan Indices depth spacing rectangles)

variable {d p B r P : ℕ} {J : Job d} {R : Measured}

def reductionBound (r P : ℕ) := (4*P+1) * (32*(r+1))^r

def nodeBound (r P : ℕ) := (2^15*(P+1))^r

def planBound (r P : ℕ) := (1+4*P)^r

def rectangleBound (r : ℕ) := 2^(91*r)

def siteBound (r P : ℕ) := planBound r P * (rectangleBound r * nodeBound r P)

def gridSize (r P : ℕ) := (2^23*P+1)^(r*2)

theorem gridSize_eq (P : ℕ) :
    Fintype.card ((Ax d × Bool) → Fin (2*(2^22*P)+1)) = gridSize (Fintype.card (Ax d)) P := by
  rw [ECSolve.Integral.card_grid,ECSolve.Integral.visits_eval,Fintype.card_prod,
    Fintype.card_bool,gridSize]

theorem visitLimit_le (r P : ℕ) : visitLimit r P ≤ (nodeBound r P:ℝ) := by
  have he : (P:ℝ)^((r:ℝ)/2) ≤ ((P:ℝ)+1)^r := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (by positivity) (by linarith : (P:ℝ) ≤ P+1) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith [Nat.cast_nonneg (α:=ℝ) r]))
  unfold nodeBound visitLimit
  push_cast
  rw [mul_pow,show (32768:ℝ) = 2^15 by norm_num]
  have hne : 0 ≤ ((2:ℝ)^15)^r := by positivity
  exact mul_le_mul_of_nonneg_left he hne

theorem reductionLimit_le (r P : ℕ) :
    ((4*P+1:ℕ):ℝ)*reductionLimit r ≤ (reductionBound r P:ℝ) := by
  have he : Real.sqrt (r:ℝ) ≤ r+1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [Nat.cast_nonneg (α:=ℝ) r]⟩
  unfold reductionBound reductionLimit
  push_cast
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) (by positivity)) (by positivity)

structure Counts (r P : ℕ) (out : Job.Report) : Prop where
  reduction : out.2 ≤ planBound r P * reductionBound r P
  ellipsoid : out.1.2.1 ≤ siteBound r P
  sites : out.1.2.2 ≤ out.1.2.1

namespace Job

theorem Valid.levels (h : J.Valid p B) (i : Ax d) :
    depth J.P J.b i ≤ J.P := by
  have hb : 2 ≤ B := by exact_mod_cast h.budget.sides
  exact (Smoothing.levels_le_max _ _ _).trans
    (Smoothing.maxLevel_le_precision h.budget.dim h.budget.lower.1 (by omega) h.budget.log
      (log_side h.budget) J.b h.sides)

theorem Valid.plans (h : J.Valid p B) :
    Fintype.card J.Plans ≤ planBound (Fintype.card (Ax d)) J.P :=
  Smoothing.plan_count_le h.levels

theorem Valid.tiles (h : J.Valid p B) (c : J.Plans) :
    (Gauss.tiles J.P c).card ≤ rectangleBound (Fintype.card (Ax d)) := by
  rw [tiles_eq]
  exact Smoothing.rectangle_count h.budget.dim h.budget.big c

theorem Valid.site (h : J.Valid p B) (hR : Correct R) (c : J.Plans) (v : Indices (Ax d)) :
    let t := (J.trace R c).1
    (J.tile t c v).2.2 ≤ (J.tile t c v).2.1 ∧
      (J.tile t c v).2.1 ≤ nodeBound (Fintype.card (Ax d)) J.P := by
  obtain ⟨_,_,hm⟩ := h.matches hR c
  have hr := hm.report v
  exact ⟨hr.nodes,Nat.cast_le.mp (hr.count.trans (visitLimit_le _ _))⟩

theorem Valid.plan (h : J.Valid p B) (hR : Correct R) (c : J.Plans) :
    let r := Fintype.card (Ax d)
    (J.block R c).2 ≤ reductionBound r J.P ∧
    (J.block R c).1.2.1 ≤ rectangleBound r * nodeBound r J.P ∧
    (J.block R c).1.2.2 ≤ (J.block R c).1.2.1 := by
  simp only [block,Prod.snd_sum,Prod.fst_sum]
  refine ⟨Nat.cast_le.mp ((h.prepare hR c).2.trans (reductionLimit_le _ _)),?_,?_⟩
  · apply (Finset.sum_le_sum (fun v _ => (h.site hR c v).2)).trans
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (h.tiles c)
  · exact Finset.sum_le_sum (fun v _ => (h.site hR c v).1)

theorem Valid.counts (h : J.Valid p B) (hR : Correct R) :
    Counts (Fintype.card (Ax d)) J.P (J.run R) := by
  rw [run_eq]
  constructor
  · rw [Prod.snd_sum]
    apply (Finset.sum_le_sum (fun c _ => (h.plan hR c).1)).trans
    rw [Finset.sum_const,smul_eq_mul,Finset.card_univ]
    exact Nat.mul_le_mul_right _ h.plans
  · simp only [Prod.fst_sum,Prod.snd_sum]
    apply (Finset.sum_le_sum (fun c _ => (h.plan hR c).2.1)).trans
    rw [Finset.sum_const,smul_eq_mul,Finset.card_univ]
    exact Nat.mul_le_mul_right _ h.plans
  · simp only [Prod.fst_sum,Prod.snd_sum]
    exact Finset.sum_le_sum (fun c _ => (h.plan hR c).2.2)

end Job

theorem counts (S : Phase d) (b : ℕ) (hm : 0 < S.m) :
    Counts (d+1) (working S b) (measured HKZ.run S b) := by
  rw [measured]
  split
  next hp =>
    rw [← axes_card]
    exact (job_valid S b hm hp).counts hkz_correct
  next => exact ⟨Nat.zero_le _,Nat.zero_le _,le_rfl⟩

def visits (S : Phase d) (b : ℕ) : ℕ :=
  let out := measured HKZ.run S b
  out.2 + out.1.2.1 + out.1.2.2 * gridSize (d+1) (working S b)

def countBound (r P : ℕ) :=
  planBound r P * reductionBound r P + siteBound r P + siteBound r P * gridSize r P

theorem visits_le (S : Phase d) (b : ℕ) (hm : 0 < S.m) :
    visits S b ≤ countBound (d+1) (working S b) := by
  have h := counts S b hm
  exact Nat.add_le_add (Nat.add_le_add h.reduction h.ellipsoid)
    (Nat.mul_le_mul_right _ (h.sites.trans h.ellipsoid))

#print axioms counts
#print axioms visits_le

end ECSolve.Gauss
