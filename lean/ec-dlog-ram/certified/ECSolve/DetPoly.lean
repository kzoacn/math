import ECSolve.DetProgram

/-!
# Polynomial binary computation of exact determinants and inverses

The numerical dimension bound is linear in the explicit input table
length. For random-access inputs it is an explicit hypothesis. All
theorems include the empty matrix, singular matrices, and the integer
total inverse when the determinant is not a unit.
-/

namespace ECSolve.Det

open Integral TraceCRT.BinaryPT

variable {I : Type} {X : I → Tree} {r : I → ℕ}

theorem packed_rank {A : I → Type} [∀ i, Pack (A i)]
    {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (A i)} (hM : P X M) :
    P X r ∧ Small X r :=
  Program.fin_length (v := fun i x y => M i x y) hM

section Rational

variable {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}

theorem qdet_packed (hM : P X M) : P X (fun i => (M i).det) :=
  (Eliminate.evaluate_program (packed_rank hM).1 (packed_rank hM).2 hM).congr
    fun _ => Eliminate.evaluate_eq _

theorem qdet_small (hr : P X r) (hs : Small X r)
    (hM : PF₂ X (fun i x y => M i x y)) : P X (fun i => (M i).det) :=
  qdet_packed (Program.fin_matrix hr hs hr hs hM)

theorem qadj_small (hr : P X r) (hs : Small X r)
    (hM : PF₂ X (fun i x y => M i x y)) : PF₂ X (fun i x y => (M i).adjugate x y) := by
  refine adjugate_of_det ?_ hM
  intro J Y σ he N hN
  exact qdet_small (hr.pull he) (hs.pull he) hN

theorem qinv_small (hr : P X r) (hs : Small X r)
    (hM : PF₂ X (fun i x y => M i x y)) : PF₂ X (fun i x y => (M i)⁻¹ x y) :=
  qinv_of_adj (qdet_small hr hs hM) (qadj_small hr hs hM)

theorem qadj_packed (hM : P X M) : P X (fun i => (M i).adjugate) := by
  obtain ⟨hr,hs⟩ := packed_rank hM
  exact Program.fin_matrix hr hs hr hs (qadj_small hr hs (Program.fin_matrix_entries hM))

theorem qinv_packed (hM : P X M) : P X (fun i => (M i)⁻¹) := by
  obtain ⟨hr,hs⟩ := packed_rank hM
  exact Program.fin_matrix hr hs hr hs (qinv_small hr hs (Program.fin_matrix_entries hM))

end Rational

section Integer

variable {M : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}

theorem idet_small (hr : P X r) (hs : Small X r)
    (hM : PF₂ X (fun i x y => M i x y)) : P X (fun i => (M i).det) := by
  have h := qdet_small (M := fun i => (M i).map (fun z => (z : ℚ))) hr hs
    (fun {_ _ _} he {_ _} hx hy => (hM he hx hy).qint)
  exact h.qnum.congr fun i => by rw [← Int.cast_det, Rat.num_intCast]

theorem iadj_small (hr : P X r) (hs : Small X r)
    (hM : PF₂ X (fun i x y => M i x y)) : PF₂ X (fun i x y => (M i).adjugate x y) := by
  refine adjugate_of_det ?_ hM
  intro J Y σ he N hN
  exact idet_small (hr.pull he) (hs.pull he) hN

theorem iinv_small (hr : P X r) (hs : Small X r)
    (hM : PF₂ X (fun i x y => M i x y)) : PF₂ X (fun i x y => (M i)⁻¹ x y) :=
  iinv_of_adj (idet_small hr hs hM) (iadj_small hr hs hM)

theorem idet_packed (hM : P X M) : P X (fun i => (M i).det) :=
  idet_small (packed_rank hM).1 (packed_rank hM).2 (Program.fin_matrix_entries hM)

theorem iadj_packed (hM : P X M) : P X (fun i => (M i).adjugate) := by
  obtain ⟨hr,hs⟩ := packed_rank hM
  exact Program.fin_matrix hr hs hr hs (iadj_small hr hs (Program.fin_matrix_entries hM))

theorem iinv_packed (hM : P X M) : P X (fun i => (M i)⁻¹) := by
  obtain ⟨hr,hs⟩ := packed_rank hM
  exact Program.fin_matrix hr hs hr hs (iinv_small hr hs (Program.fin_matrix_entries hM))

end Integer

end ECSolve.Det
