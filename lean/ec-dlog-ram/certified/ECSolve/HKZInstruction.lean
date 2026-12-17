import ECSolve.HKZExecution
import ECSolve.Primitive

/-!
# Binary programs for the stack instructions of Gram reduction

The only integer block updates are the initial LLL basis, extending
a projected change, shortening a leading pair, and extending a primitive
shortest vector on the final branch.
-/

namespace ECSolve.HKZ.Machine

open Matrix ECSolve.TraceCRT.BinaryPT
open ECSolve.Integral.Program
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid change onPrefix)
open DLog.Kannan (onTail)

private theorem prefix_apply {k n : ℕ} (hk : k ≤ n) (U : ZMat k) (i j : Fin n) :
    onPrefix n U i j =
      if h : i.val < k ∧ j.val < k then U ⟨i.val,h.1⟩ ⟨j.val,h.2⟩
      else if i = j then 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [DLog.GramMatrix.onPrefix_eq]
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp [DLog.Realization.extend, DLog.Realization.pack, Matrix.one_apply, Fin.ext_iff]
  all_goals omega

variable {I : Type} {X : I → Tree} {r k : I → ℕ} {s : I → Tree} {last : I → Bool}

theorem enter_program (hr : P X r) {G : ∀ i, QMat (r i)} (hg : P X G) (hs : P X s) :
    P X (fun i => enter (G i) (s i)) :=
  (P.const X (.num 0 : Tree)).treePair (hr.raw.treePair (hg.raw.treePair hs))

theorem leave_program {M : ∀ i, ZMat (r i)} (hm : P X M) (hs : P X s) :
    P X (fun i => leave (M i) (s i)) := hs.treePair hm.raw

theorem prefix_program (hr : P X r) (hs : Small X r) (hk : P X k) (hle : ∀ i, k i ≤ r i)
    {M : ∀ i, ZMat (k i)} (hm : P X M) :
    P X (fun i => onPrefix (r i) (M i)) := by
  apply fin_matrix hr hs hr hs
  intro J Y σ hσ i j hi hj
  have hb := (hi.finVal.nlt (hk.pull hσ)).band (hj.finVal.nlt (hk.pull hσ))
  apply hb.boolCases
  · intro L Z τ hτ h
    have hlt (t) : (i (τ t)).val < k (σ (τ t)) ∧ (j (τ t)).val < k (σ (τ t)) := by
      simpa using h t
    have hx := (hi.finVal.pull hτ).finMk (n := fun t => k (σ (τ t))) (fun t => (hlt t).1)
    have hy := (hj.finVal.pull hτ).finMk (n := fun t => k (σ (τ t))) (fun t => (hlt t).2)
    apply (fin_matrix_entries hm (hσ.trans hτ) hx hy).congr
    intro t
    simp only [prefix_apply (hle (σ (τ t))), dif_pos (hlt t)]
  · intro L Z τ hτ h
    have he := ((hi.pull hτ).eq (hj.pull hτ)).ite (P.const Z (1:ℤ)) (P.const Z (0:ℤ))
    apply he.congr
    intro t
    have hlt : ¬ ((i (τ t)).val < k (σ (τ t)) ∧ (j (τ t)).val < k (σ (τ t))) := by
      simpa using h t
    simp only [prefix_apply (hle (σ (τ t))), dif_neg hlt]

theorem onTail_program (hr : P X r) (hs : Small X r) {M : ∀ i, ZMat (r i)} (hm : P X M) :
    P X (fun i => onTail (M i)) := by
  let c := fun i => Vector.ofFn (0 : Fin (r i) → ℤ)
  have hc : P X (fun i => (c i).get) := by
    apply fin_vec hr hs
    intro J Y σ _ j _
    exact (P.const Y (0:ℤ)).congr fun t => by simp [c]
  apply (Program.extend_program hr hs hc hm).congr
  intro i
  ext a b
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [DLog.RationalLLL.extend, onTail, c]

theorem first_program (hr : P X r) (hs : Small X r) :
    P X (fun i => DLog.GramShortest.first (r i)) := by
  apply fin_vec hr hs
  intro J Y σ _ j hj
  exact (hj.finVal.eq (P.const Y 0)).ite (P.const Y (1:ℤ)) (P.const Y (0:ℤ))

variable {G : ∀ i, QMat (r i+3)} {U V : ∀ i, ZMat (r i+3)}
    {M : ∀ i, ZMat (r i+2)}

theorem frame_program (hr : P X r) (hl : P X last) (hg : P X G) (hu : P X U) (hs : P X s) :
    P X (fun i => frame (last i) (G i) (U i) (s i)) :=
  hl.raw.treePair (hr.raw.treePair (hg.raw.treePair (hu.raw.treePair hs)))

theorem dispatch_program (hr : P X r) (hd : Small X r) (hl : P X last) (hg : P X G)
    (hu : P X U) (hs : P X s) : P X (fun i => dispatch (last i) (G i) (U i) (s i)) := by
  have hh := Program.rebase hr.succ.succ.succ hd.succ.succ.succ hg hu
  exact enter_program hr.succ.succ (Program.project hr.succ.succ hd.succ.succ hh)
    (frame_program hr hl hg hu hs)

theorem pair_program (hr : P X r) (hd : Small X r) (hg : P X G) (hv : ∀ i, Valid (G i)) :
    P X (fun i => DLog.ReductionSpec.pair (G i)) := by
  have hk (i) : 2 ≤ r i+3 := by omega
  have ha := Program.leading (P.const X 2) (Small.const X 2) hg hk
  have hb := Program.gauss ha (fun i => leading_valid (hv i) (hk i))
  exact prefix_program hr.succ.succ.succ hd.succ.succ.succ (P.const X 2) hk hb

theorem lift_program (hr : P X r) (hd : Small X r) (hg : P X G) (hu : P X U) (hm : P X M)
    (hv : ∀ i, Valid (G i)) (hx : ∀ i, IsUnit (U i)) (hy : ∀ i, IsUnit (M i)) :
    P X (fun i => lift (G i) (U i) (M i)) := by
  have hn := hr.succ.succ.succ
  have ht := hd.succ.succ.succ
  have hb := Program.imul hn ht hu (onTail_program hr.succ.succ hd.succ.succ hm)
  have hc := Program.rebase hn ht hg hb
  have hv' := fun i => (hv i).change ((hx i).mul (DLog.Kannan.onTail_unit (hy i)))
  exact Program.imul hn ht hb (Program.size_program hn ht hc hv')

theorem finish_program (hr : P X r) (hd : Small X r) (hg : P X G) (hu : P X U)
    {z : ∀ i, Fin (r i+3) → ℤ} (hz : P X z) (hs : P X s)
    (hv : ∀ i, Valid (G i)) (hx : ∀ i, IsUnit (U i)) :
    P X (fun i => finish (G i) (U i) (z i) (s i)) := by
  have hn := hr.succ.succ.succ
  have ht := hd.succ.succ.succ
  have hb := Program.imul hn ht hu (ECSolve.Primitive.extend_packed hz)
  have hc := Program.rebase hn ht hg hb
  have hv' := fun i => (hv i).change ((hx i).mul (DLog.PrimitiveColumn.extend_unit (z i)))
  have hl := Program.lll hn ht hc hv'
  have he := dispatch_program hr hd (P.const X true) hg (Program.imul hn ht hb hl) hs
  exact (hz.eq (first_program hn ht)).ite (leave_program hu hs) he

end ECSolve.HKZ.Machine
