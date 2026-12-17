import ECSolve.PaperNewtonFactors
import ECSolve.PaperBranchEvaluate

/-! Apply the damped congruence transform to the flattened shell weights.
One norm table per level and one top ball suffice, including padded places. -/
noncomputable section
namespace ECSolve.ShortBox.Lifted.Grid
open Finset Damping Windows
structure Weights (A m : ℕ) where
  weight : Fin (cutoff A m+1) → ℤ

variable {A V m g k : ℕ} (l : Weights A m)

def axes (V g : ℕ) : Fin (g+1) → Damping.Axis :=
  Fin.cons ⟨V+1,by omega,fun _ => 1⟩ (fun _ : Fin g =>
    ⟨cutoff A m+1,by omega,fun j => (l.weight ⟨min j (cutoff A m),by omega⟩ : ℂ)⟩)

def norms (x : Point m g) : Fin (g+1) → ℕ :=
  Fin.cons (∑ i, (x.2 i)^2).toNat (fun i => (normSq (x.1 i)).toNat)

def factorAt (x : Point m g) := ∏ i, l.weight (index (cutoff A m) (x.1 i))

theorem coeff_prod (l : Level A m) (x : Point m g) :
    coeff l x = ∏ i, l.weight (index (cutoff A m) (x.1 i)) := by
  induction g with
  | zero => simp [coeff]
  | succ g ih => rw [coeff,ih,Fin.prod_univ_succ]; rfl

theorem targets (d : Fin m → ℕ) (x : Point m g) :
    value (axes l V g) (norms x) =
      if x ∈ Free.space A V g d then (factorAt l x:ℂ) else 0 := by
  have hh : (∀ i, norms x i < (axes l V g i).width) ↔ x ∈ Free.space A V g d := by
    rw [Free.mem_space,Fin.forall_fin_succ]
    simp only [axes,norms,Fin.cons_zero,Fin.cons_succ]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨fun j => by specialize h' j; omega,by omega⟩
    · rintro ⟨h,h'⟩
      exact ⟨by omega,fun j => by specialize h j; omega⟩
  split
  next hx =>
    have ht := hh.mpr hx
    unfold value
    simp_rw [Damping.Axis.target,ite_eq_left (ht _)]
    rw [Fin.prod_univ_succ,factorAt,Int.cast_prod]
    simp [axes,norms,index]
  next hx => exact outside _ _ (mt hh.mp hx)

def accept (w : Fin k → Interval) (x : Fin k → ℤ) :=
  ∀ i, (w i).left ≤ x i ∧ x i < (w i).left + (w i).len

theorem accept_eq (w : Fin k → Interval) (x : Fin k → ℤ) [Decidable (accept w x)] :
    (indicator w x : ℂ) = if accept w x then 1 else 0 := by
  split
  next h => simp [indicator,Interval.cut_eq,h _]
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    rw [indicator,prod_eq_zero (mem_univ i) (by rw [Interval.cut_eq,ite_eq_right hi])]
    simp

open scoped Classical in
theorem damped_grid (d : Fin m → ℕ) (w : Fin k → Interval) (x : Point m g → Fin k → ℤ)
    (u : Point m g → ℂ) :
    exactSum (axes l V g) norms (masked u w x) =
      ∑ y ∈ Free.space A V g d, if accept w (x y) then (factorAt l y:ℂ) * u y else 0 := by
  unfold exactSum
  rw [tsum_eq_sum (s := Free.space A V g d) (fun y hy => by rw [targets l d,ite_eq_right hy,mul_zero])]
  refine sum_congr rfl fun y hy => ?_
  rw [targets l d,ite_eq_left hy,masked,accept_eq]
  split <;> ring
end ECSolve.ShortBox.Lifted.Grid
