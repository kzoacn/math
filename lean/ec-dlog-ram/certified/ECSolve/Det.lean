import ECSolve.DetLeibniz
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Uniform binary programs for adjugates and total inverses

One determinant on a matrix with a single row replaced suffices for an
entry of the adjugate. This includes rank zero. Over the integers the
total inverse is zero whenever the determinant is not a unit.
-/

namespace ECSolve.Det

open TraceCRT.BinaryPT

variable {I : Type} {X : I → Tree} {r : I → ℕ}

/-- A determinant routine stable under changes of input and changes of
entries gives an entrywise adjugate routine for the same dimensions. -/
theorem adjugate_of_det {R : Type} [CommRing R] [Pack R]
    (hd : ∀ {J : Type} {Y : J → Tree} {σ : J → I}, TraceCRT.BinaryPT.Sub X Y σ →
      ∀ {N : ∀ t, Matrix (Fin (r (σ t))) (Fin (r (σ t))) R},
        PF₂ Y (fun t x y => N t x y) → P Y (fun t => (N t).det))
    {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hM : PF₂ X (fun i x y => M i x y)) :
    PF₂ X (fun i x y => (M i).adjugate x y) := by
  intro J Y σ he x y hx hy
  simp only [Matrix.adjugate_apply]
  refine hd he ?_
  intro L Z τ ht a b ha hb
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  exact (ha.eq (hy.pull ht)).ite
    ((hb.eq (hx.pull ht)).ite (P.const Z (1 : R)) (P.const Z (0 : R)))
    (hM (he.trans ht) ha hb)

theorem qadj {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} (hr : P X r)
    (hs : Small X (fun i => (r i + 2)^(r i + 1)))
    (hM : PF₂ X (fun i x y => M i x y)) : PF₂ X (fun i x y => (M i).adjugate x y) := by
  refine adjugate_of_det ?_ hM
  intro J Y σ he N hN
  exact qdet (hr.pull he) (hs.pull he) hN

theorem iadj {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ} (hr : P X r)
    (hs : Small X (fun i => (r i + 2)^(r i + 1)))
    (hM : PF₂ X (fun i x y => M i x y)) : PF₂ X (fun i x y => (M i).adjugate x y) := by
  refine adjugate_of_det ?_ hM
  intro J Y σ he N hN
  exact idet (hr.pull he) (hs.pull he) hN

theorem inverse_int {z : I → ℤ} (hz : P X z) : P X (fun i => Ring.inverse (z i)) := by
  have h := (hz.eq (P.const X (1 : ℤ))).bor (hz.eq (P.const X (-1 : ℤ)))
  apply (h.bite hz (P.const X (0 : ℤ))).congr
  intro i
  by_cases hu : IsUnit (z i)
  · rw [Ring.inverse_of_isUnit hu, Int.units_inv_eq_self, IsUnit.unit_spec]
    exact if_pos (by simpa only [Bool.or_eq_true, decide_eq_true_eq] using Int.isUnit_iff.mp hu)
  · rw [Ring.not_isUnit_iff_inverse_eq_zero.mp hu]
    exact if_neg (by simpa only [Bool.or_eq_true, decide_eq_true_eq, ← Int.isUnit_iff] using hu)

theorem qinv_of_adj {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
    (hd : P X (fun i => (M i).det)) (ha : PF₂ X (fun i x y => (M i).adjugate x y)) :
    PF₂ X (fun i x y => (M i)⁻¹ x y) := by
  intro J Y σ he x y hx hy
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul]
  exact (hd.qinv.pull he).qmul (ha he hx hy)

theorem iinv_of_adj {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}
    (hd : P X (fun i => (M i).det)) (ha : PF₂ X (fun i x y => (M i).adjugate x y)) :
    PF₂ X (fun i x y => (M i)⁻¹ x y) := by
  intro J Y σ he x y hx hy
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  exact ((inverse_int hd).pull he).imul (ha he hx hy)

theorem qinv {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} (hr : P X r)
    (hs : Small X (fun i => (r i + 2)^(r i + 1)))
    (hM : PF₂ X (fun i x y => M i x y)) : PF₂ X (fun i x y => (M i)⁻¹ x y) :=
  qinv_of_adj (qdet hr hs hM) (qadj hr hs hM)

theorem iinv {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ} (hr : P X r)
    (hs : Small X (fun i => (r i + 2)^(r i + 1)))
    (hM : PF₂ X (fun i x y => M i x y)) : PF₂ X (fun i x y => (M i)⁻¹ x y) :=
  iinv_of_adj (idet hr hs hM) (iadj hr hs hM)

end ECSolve.Det
