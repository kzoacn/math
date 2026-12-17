import ECSolve.HKZIterate

/-!
# Uniform binary programs for exact LLL and Gauss reduction

Only positive definiteness, the packed rational entries and the dimension
are needed. The loop uses the actual rational algorithm's fuel and keeps a
constant state after the first pass with no exchange.
-/

namespace ECSolve.HKZ.Program

open Matrix ECSolve.TraceCRT.BinaryPT
open ECSolve.Integral.Program
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.GramMatrix (Valid)
open DLog.RationalLLL (readTable)

variable {I : Type} {X : I → Tree} {r h b : I → ℕ} {δ : I → ℚ}
    {G : ∀ i, QMat (r i)} {M : ∀ i, ZMat (r i)}

theorem swap_columns (hr : P X r) (hs : Small X r) (hM : P X M)
    {a b : ∀ i, Fin (r i)} (ha : P X a) (hb : P X b) :
    P X (fun i => (M i).submatrix id (Equiv.swap (a i) (b i))) := by
  apply fin_matrix hr hs hr hs
  intro J Y σ hσ u v hu hv
  have h1 := ha.pull hσ
  have h2 := hb.pull hσ
  have he := (hv.eq h1).ite h2 ((hv.eq h2).ite h1 hv)
  apply (fin_matrix_entries hM hσ hu he).congr
  intro t
  simp only [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_def]

theorem update_program (hr : P X r) (hs : Small X r) (hM : P X M)
    {s : ∀ i, PassData (r i)} (hp : P X s) :
    P X (fun i => update (M i) (s i)) := by
  apply hp.snd.optionCases
  · intro J Y σ hσ hv
    have ht := imul (hr.pull hσ) (hs.pull hσ) (hM.pull hσ) (hp.fst.pull hσ)
    apply (ht.pair (P.const Y true)).congr
    intro t
    rw [update, hv t]
  · intro J Y σ hσ v hv hj
    have hx := swap_columns (hr.pull hσ) (hs.pull hσ) (hp.fst.pull hσ) hj.fst hj.snd
    have ht := imul (hr.pull hσ) (hs.pull hσ) (hM.pull hσ) hx
    apply (ht.pair (P.const Y false)).congr
    intro t
    rw [update, hv t]

theorem advance_program (hr : P X r) (hs : Small X r) (hd : P X δ) (hG : P X G)
    (hv : ∀ i, Valid (G i)) {u : ∀ i, LState (r i)} (hu : P X u)
    (hm : ∀ i, IsUnit (u i).1) : P X (fun i => advance (δ i) (G i) (u i)) := by
  have hc := rebase hr hs hG hu.fst
  have hp := sweep_program hr hs hd hc (fun i => (hv i).change (hm i))
  exact hu.snd.bite hu (update_program hr hs hu.fst hp)

theorem iterateWidth_small (hr : Small X r) (hh : Small X h) (hb : Small X b) :
    Small X (fun i => iterateWidth (r i) (h i) (b i)) := by
  have hi := inverseBits_small hr ((hh.mul hr).mul hr) (Small.const X 0) hh
  exact ((zWidth_small hr ((hh.add (hr.add hb)).add hi).succ).add (Small.const X 2)).succ

theorem lll_loop (hr : P X r) (hs : Small X r) (hδ : P X δ) (hd : ∀ i, δ i ≤ 1)
    (hG : P X G) (hv : ∀ i, Valid (G i)) :
    P X (fun i => readTable (DLog.RationalLLL.run (δ i) (G i))) := by
  let st := fun i m => (advance (δ i) (G i))^[m] (1,false)
  obtain ⟨hfn, hfs⟩ := fuel hr hs hG hv
  obtain ⟨k, hk⟩ := iterateWidth_small hs hG.width hfs
  have hin := (eye hr hs).pair (P.const X false)
  refine (hfn.loop (A := fun i _ => LState (r i)) hfs st
    ⟨k, fun i m _ => (advance_width (hv i) (hd i) m).trans (hk i)⟩ hin ?_).fst.congr ?_
  · intro J Y σ hσ j _ _ ht
    have hu := advance_program (hr.pull hσ) (hs.pull hσ) (hδ.pull hσ) (hG.pull hσ)
      (fun t => hv (σ t)) ht
      (fun t => (advance_invariant (hv (σ t)) (height_of_width (hv (σ t))).diag
        (hd (σ t)) (j t)).unit)
    exact hu.congr fun _ => (Function.iterate_succ_apply' _ _ _).symm
  · exact fun _ => (run_eq_advance _ _).symm

theorem lll (hr : P X r) (hs : Small X r) (hG : P X G) (hv : ∀ i, Valid (G i)) :
    P X (fun i => DLog.RationalLLL.lll (G i)) :=
  lll_loop hr hs (P.const X (3/4:ℚ)) (fun _ => by norm_num) hG hv

theorem gauss {G : I → QMat 2} (hG : P X G) (hv : ∀ i, Valid (G i)) :
    P X (fun i => DLog.RationalLLL.gauss (G i)) :=
  lll_loop (P.const X 2) (Small.const X 2) (P.const X (1:ℚ)) (fun _ => le_rfl) hG hv

end ECSolve.HKZ.Program
