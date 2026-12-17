import ECSolve.PaperGridSolve

namespace ECSolve.ShortBox.Lifted.Grid
open Finset Windows
open scoped Classical
variable {A m g k ℓ : ℕ} (l : Level A m) (V : ℕ)

def reduced (ℓ : ℕ) : Weights A m :=
  ⟨fun j => ((l.weight j:ZMod ℓ).val:ℤ)⟩

theorem reduced_small [NeZero ℓ] : Small (reduced l ℓ) (Nat.clog 2 ℓ) := by
  intro i
  rw [reduced,Int.natAbs_natCast]
  exact (ZMod.val_lt _).le.trans (Nat.le_pow_clog (by decide) _)

theorem reduced_factor [NeZero ℓ] (y : Point m g) :
    (factorAt (reduced l ℓ) y:ZMod ℓ) = (coeff l y:ZMod ℓ) := by
  simp [factorAt,reduced,coeff_prod]

variable (w : Fin k → Interval) (x : Point m g → Fin k → ℤ)
    {I : Type} [Fintype I] (b : I → ZMod ℓ) (e : Point m g → I → ℤ)

def evaluate (b : I → ZMod ℓ) (s : Tables (reduced l ℓ) V g) : ZMod ℓ :=
  if ∀ i, b i ≠ 0 then solve (reduced l ℓ) V (Nat.clog 2 ℓ) ℓ s else 0

theorem evaluate_eq [Fact ℓ.Prime] (d : Fin m → ℕ)
    (s : Tables (reduced l ℓ) V g)
    (hs : (∀ i, b i ≠ 0) → accurate (reduced l ℓ) V w x b e (Nat.clog 2 ℓ) s)
    (he : ∀ y ∈ Free.space A V g d, accept w (x y) → ∀ i, 0 < e y i) :
    evaluate l V b s = ∑ y ∈ Free.space A V g d,
      if accept w (x y) then (coeff l y:ZMod ℓ) * ∏ i, b i ^ (e y i).toNat else 0 := by
  unfold evaluate
  split
  next hb =>
    rw [solve_correct _ V w x b e d (reduced_small l) hb _ (hs hb)]
    refine sum_congr rfl fun y hy => ?_
    by_cases h : accept w (x y)
    · rw [side,ite_eq_left h,reduced_factor,ite_eq_left h]
      congr 1
      exact prod_congr rfl fun i _ => by rw [← zpow_natCast,Int.toNat_of_nonneg (he y hy h i).le]
    · simp [side,h]
  next hb =>
    obtain ⟨i,hi⟩ := not_forall.mp hb
    symm
    refine sum_eq_zero fun y hy => ?_
    split
    next h =>
      rw [prod_eq_zero (mem_univ i) (by
        have := he y hy h i
        rw [not_ne_iff.mp hi,zero_pow (by omega)]),mul_zero]
    · rfl
end ECSolve.ShortBox.Lifted.Grid
