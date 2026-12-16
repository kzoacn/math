import ECSolve.DetBasic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A determinant program over a finite interval

Use all functions instead of constructing a list of permutations. Each
strictly ordered pair of arguments contributes the sign of the comparison
of their images, so every collision kills its whole summand. Evaluating
the functions by radix digits makes the iteration count explicit.
-/

namespace ECSolve.Det

open TraceCRT.BinaryPT

variable {n : ℕ}

/-- The comparison product is zero off the permutations. -/
def weight (f : Fin n → Fin n) : ℤ :=
  ∏ j, ∏ i, if i < j then
    (if f i = f j then 0 else if f i < f j then 1 else -1)
    else 1

theorem weight_perm (σ : Equiv.Perm (Fin n)) :
    weight σ = (Equiv.Perm.sign σ : ℤ) := by
  rw [weight, σ.sign_eq_prod_prod_Iio, Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have he : Finset.univ.filter (fun i => i < j) = Finset.Iio j := by ext; simp
  rw [Units.coe_prod, ← Finset.prod_filter, he]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hn := σ.injective.ne (Finset.mem_Iio.mp hi).ne
  simp [hn, apply_ite]

theorem weight_zero_of_collision {f : Fin n → Fin n} {i j : Fin n} (h : i < j)
    (he : f i = f j) : weight f = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [h, he]

theorem weight_zero {f : Fin n → Fin n} (h : ¬Function.Injective f) : weight f = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hn⟩ := h
  rcases hn.lt_or_gt with hlt | hgt
  · exact weight_zero_of_collision hlt he
  · exact weight_zero_of_collision hgt he.symm

def digits (j : Fin (n ^ n)) : Fin n → Fin n :=
  finFunctionFinEquiv.symm j

theorem by_functions {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    M.det = ∑ f : Fin n → Fin n, (weight f : R) * ∏ i, M (f i) i := by
  rw [Matrix.det_apply']
  refine Fintype.sum_of_injective (fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n))
    (fun _ _ h => Equiv.ext (congrFun h)) _ _ ?_ ?_
  · intro f hf
    have hn : ¬Function.Injective f := fun hi =>
      hf ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), rfl⟩
    rw [weight_zero hn, Int.cast_zero, zero_mul]
  · intro σ
    rw [weight_perm]

theorem by_digits {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    M.det = ∑ j : Fin (n ^ n), (weight (digits j) : R) * ∏ i, M (digits j i) i := by
  rw [by_functions]
  exact (Fintype.sum_equiv finFunctionFinEquiv.symm _ _ (fun _ => rfl)).symm

variable {I : Type} {X : I → Tree} {r : I → ℕ}

theorem digits_program (hr : P X r) (hs : Small X r)
    {j : ∀ i, Fin (r i ^ r i)} (hj : P X j) : PF X (fun i => digits (j i)) := by
  intro J Y σ he k hk
  have hl := (hs.pull he).mono (g := fun t => (k t).val) fun t => (k t).isLt.le
  have hu := hr.pull he
  exact ((hj.finVal.pull he).ndiv (hu.npow hk.finVal hl)).nmod hu

theorem weight_program (hr : P X r) (hs : Small X r)
    {f : ∀ i, Fin (r i) → Fin (r i)} (hf : PF X f) :
    P X (fun i => weight (f i)) := by
  unfold weight
  refine iprodFin hr hs ?_
  intro J Y σ he j hj
  refine iprodFin (hr.pull he) (hs.pull he) ?_
  intro L Z τ ht k hk
  have hu := hf (he.trans ht) hk
  have hv := (hf he hj).pull ht
  have hone := P.const Z (1 : ℤ)
  exact (hk.finVal.nlt (hj.finVal.pull ht)).ite
    ((hu.eq hv).ite (P.const Z (0 : ℤ))
      ((hu.finVal.nlt hv.finVal).ite hone (P.const Z (-1 : ℤ)))) hone

theorem qdet_visits {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} (hr : P X r)
    (hs : Small X r) (hv : Small X (fun i => r i ^ r i))
    (hM : PF₂ X (fun i x y => M i x y)) : P X (fun i => (M i).det) := by
  simp only [by_digits]
  refine (hr.npow hr hs).qsumFin hv ?_
  intro J Y σ he j hj
  have hn := hr.pull he
  have hb := hs.pull he
  have hf : PF Y (fun t => digits (j t)) := digits_program hn hb hj
  refine (weight_program hn hb hf).qint.qmul (hn.qprodFin hb ?_)
  intro L Z τ ht k hk
  exact hM (he.trans ht) (hf ht hk) hk

theorem qdet {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} (hr : P X r)
    (hs : Small X (fun i => (r i + 2)^(r i + 1)))
    (hM : PF₂ X (fun i x y => M i x y)) : P X (fun i => (M i).det) :=
  qdet_visits hr (small_rank hs) (small_visits hs) hM

theorem idet {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ} (hr : P X r)
    (hs : Small X (fun i => (r i + 2)^(r i + 1)))
    (hM : PF₂ X (fun i x y => M i x y)) : P X (fun i => (M i).det) := by
  have h := qdet (M := fun i => (M i).map (fun z => (z : ℚ))) hr hs
    (fun {_ _ _} he {_ _} hx hy => (hM he hx hy).qint)
  exact h.qnum.congr fun i => by rw [← Int.cast_det, Rat.num_intCast]

end ECSolve.Det
