import ECSolve.GaussSite
import ECSolve.IntegralSearch

/-!
# Producing the integer search data

The clearing denominator is the product over the rational Gram matrix,
center and radius. Both zero-extended arrays used by the integer
enumerator are supplied uniformly at every requested address.
-/

namespace ECSolve.Gauss.Program
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open ECSolve.Integral (Ellipsoid.Data)
open ECSolve.Integral.Program (fin_matrix_entries fin_entry fin_vec axis_entry
  point_a matrix_imag)
open BinaryEC.Enumeration (IntData)
open BinaryEC.ThetaPoisson (indexEquiv)

variable {I : Type} {X : I → Tree} {r : I → ℕ}
  {V : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
  {x : ∀ i, Fin (r i) → ℚ} {M : I → ℚ}

theorem denominator (hr : Short X r) (hv : P X V) (hx : P X x) (hm : P X M) :
    P X (fun i => IntData.inputDen (V i) (x i) (M i)) := by
  have hg : P X (fun i => ∏ a, ∏ b, ((V i a b).den:ℤ)) := by
    refine iprod hr.prog hr.bound ?_
    intro L Y σ he a ha
    refine iprod (hr.prog.pull he) (hr.bound.pull he) ?_
    intro W Z τ hu b hb
    exact (fin_matrix_entries hv (he.trans hu) (ha.pull hu) hb).qden.intCast
  have hc : P X (fun i => ∏ a, ((x i a).den:ℤ)) := by
    refine iprod hr.prog hr.bound ?_
    intro L Y σ he a ha
    exact (fin_entry (hx.pull he) ha).qden.intCast
  apply (hg.imul (hm.qden.intCast.imul hc)).congr
  intro i
  rw [IntData.inputDen,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_option]
  rfl

theorem scaled {z : I → ℤ} {q : I → ℚ} (hz : P X z) (hq : P X q) :
    P X (fun i => IntData.scaledInt (z i) (q i).num (q i).den) :=
  (hz.idivNat hq.qden).imul hq.qnum

theorem from_rationals (hr : Short X r) (hV : P X V) (hx : P X x) (hm : P X M) :
    ECSolve.Integral.Ellipsoid.Data X (fun i => IntData.fromRationals (V i) (x i) (M i)) := by
  have hd := denominator hr hV hx hm
  refine ⟨hr.prog,hr.bound,hd,scaled hd hm,?_,?_⟩
  · intro L Y σ he a b ha hb
    apply (ha.nlt (hr.prog.pull he)).boolCases
    · intro W Z τ hu hu'
      have hi (t) := of_decide_eq_true (hu' t)
      apply ((hb.pull hu).nlt (hr.prog.pull (he.trans hu))).boolCases
      · intro N T ρ ht ht'
        have hj (t) := of_decide_eq_true (ht' t)
        have hleft := (ha.pull (hu.trans ht)).finMk (fun t => hi (ρ t))
        have hright := (hb.pull (hu.trans ht)).finMk hj
        have h₀ := he.trans (hu.trans ht)
        have hc := fin_matrix_entries hV h₀ hleft hright
        apply (scaled (hd.pull h₀) hc).congr
        intro i
        dsimp only [IntData.fromRationals]
        rw [dif_pos (hi _),dif_pos (hj _)]
        rfl
      · intro N T ρ _ ht'
        apply (P.const T (0:ℤ)).congr
        intro i
        simp only [IntData.fromRationals,dif_pos (hi _),dif_neg (of_decide_eq_false (ht' i))]
    · intro W Z τ _ hu
      apply (P.const Z (0:ℤ)).congr
      intro i
      simp only [IntData.fromRationals,dif_neg (of_decide_eq_false (hu i))]
  · intro L Y σ he a ha
    apply (ha.nlt (hr.prog.pull he)).boolCases
    · intro W Z τ hu hu'
      have hi (t) := of_decide_eq_true (hu' t)
      have hc := fin_entry (hx.pull (he.trans hu)) ((ha.pull hu).finMk hi)
      apply (scaled (hd.pull (he.trans hu)) hc).congr
      intro i
      dsimp only [IntData.fromRationals]
      rw [dif_pos (hi i)]
      rfl
    · intro W Z τ _ hu
      apply (P.const Z (0:ℤ)).congr
      intro i
      simp only [IntData.fromRationals,dif_neg (of_decide_eq_false (hu i))]

variable {d : I → ℕ} {T : ∀ i, Table (d i)} {u : ∀ i, QPoint (d i)}
  {p : I → ℕ}

theorem data_program (hd : P X d) (hs : Small X d)
    (hT : P X T) (hu : P X u) (hp : P X p) :
    ECSolve.Integral.Ellipsoid.Data X (fun i => searchData (T i) (u i) (p i)) := by
  have hr := axis_count hd
  have hw := axis_small hs
  have hc : P X (fun i => (u i).a ∘ order (d i)) := by
    refine fin_vec hr hw ?_
    intro L Y σ he j hj
    exact axis_entry ((point_a hu).pull he) (order_at hj)
  exact from_rationals ⟨hr,hw⟩ (reorder_program hd hs (matrix_imag hd hs hT))
    hc ((P.const X (70^2:ℚ)).qmul hp.qnat)

theorem index_program (hd : P X d) (hs : Small X d)
    {v : ∀ i, Fin (Fintype.card (Ax (d i))) → ℤ} (hv : P X v) :
    P X (fun i => indexEquiv (order (d i)) (v i)) := by
  refine ECSolve.Integral.Program.axis_vec hd hs ?_
  intro L Y σ he a ha
  exact fin_entry (hv.pull he) (index_at ha)

end ECSolve.Gauss.Program
