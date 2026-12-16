import ECSolve.PaperUniformizerLiftBudget

namespace ECSolve.ShortBox.Teich.RAM
open Primary TraceRead ECIdentity Joint FineDigits FineDigits.Signed Expand
open FineDigits.Newton.Formula.Setup ECIdentity.Digits
attribute [local instance] Pullback.colOrder
variable (B : Presentation) (M a : ℕ)

def load (u : List B.K) (rows : List (List B.K)) :=
  byOrder (Newton.Formula.Setup.tagOrder a) fun j =>
    let xs := Newton.inputs a u rows j
    let t := Vector.ofFn (fun i : Fin (M+1) => xs.getD i.val 0)
    (⟨fun i => if hi : i < M+1 then t[i] else 0,
      128*(edgeSlots a+1)*(M+1)^2⟩ : Run (ℕ → B.K))

theorem load_cost (u : List B.K) (rows : List (List B.K)) :
    (load B M a u rows).cost ≤ tariff (1+edgeTags a) (128*(edgeSlots a+1)*(M+1)^2) :=
  byOrder_cost _ _ fun _ => le_rfl

variable {M a}
theorem load_correct (u : List B.K) (rows : List (List B.K)) (V : (PowerSeries B.K)ˣ)
    (C : Inputs (PowerSeries B.K) a)
    (h : ∀ j, TraceRead.Dense.decode (Newton.inputs a u rows j) =
      PowerSeries.trunc (M+1) (row V (reorder C) j).val) :
    Correct B M (load B M a u rows).val V C := by
  intro j i hi
  simp only [load,byOrder_val,dite_eq_left hi,Vector.getElem_ofFn]
  rw [← TraceRead.Dense.coeff_getD,h,PowerSeries.coeff_trunc,ite_eq_left hi]

theorem slots_correct (T : Family.Data (Col a) B.K) (c : Edge.Label a → B.Kˣ)
    (ε : Degree.Signs a) (u : List B.K) (V : (PowerSeries B.K)ˣ)
    (hu : TraceRead.Dense.decode u = PowerSeries.trunc (M+1) V.val) :
    let xs := (Uniformizer.slotsAt M T.o T.F.a T.F.r T.F.s T.x T.z (c ∘ labelOrder a) ε).val
    Correct B M (load B M a u xs).val V (branchBases (T.path ε) (T.seed ε) c) := by
  intro xs
  apply load_correct
  intro j
  have he : (TateAddition.unitMap PowerSeries.C ∘ (c ∘ labelOrder a)) =
      (liftUnits c ∘ Edge.label a) ∘ extPerm a := by
    funext i
    simp only [Function.comp_apply,label_reindex,liftUnits]
  have hh := Newton.inputs_eq T (c ∘ labelOrder a) ε hu j
  dsimp only at hh
  rw [he] at hh
  exact hh

theorem prepared (T : Family.Data (Col a) B.K) (c : Edge.Label a → B.Kˣ)
    (ε : Degree.Signs a) (M : ℕ) (hΔ : T.F.curve.Δ ≠ 0) :
    let xs := (Uniformizer.slotsAt M T.o T.F.a T.F.r T.F.s T.x T.z (c ∘ labelOrder a) ε).val
    let u := (Uniformizer.compute M T.o T.F.a T.F.r T.F.s T.x T.z).val
    0 < u.1 ∧ u.1 ≤ 5 ∧ ∃ V : (PowerSeries B.K)ˣ,
      ((T.path ε).main (T.seed ε)).t = PowerSeries.X^u.1 * V.val ∧
      Correct B M (load B M a u.2 xs).val V (branchBases (T.path ε) (T.seed ε) c) := by
  obtain ⟨_,h₁,h₂,_,V,hv,hu⟩ := Uniformizer.compute_spec T ε M hΔ
  exact ⟨h₁,h₂,V,hv,slots_correct B T c ε _ V hu⟩

end ECSolve.ShortBox.Teich.RAM
