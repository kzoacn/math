import ECSolve.HKZSuffix

/-!
# A binary program for one level of a size-reduction pass

A pass stores its integer change of basis and an optional adjacent pair.
The next larger block first computes the nearest-integer corrections
from the reduced suffix, then performs the adjacent comparison.
-/

namespace ECSolve.HKZ

open Matrix ECSolve.TraceCRT.BinaryPT
open ECSolve.Integral.Program
open DLog.RationalGeometry (QMat)
open DLog.Realization (ZMat)
open DLog.RationalLLL (sweep readTable coefficients corrections extend firstViolation)

abbrev PassData (n : ℕ) := ZMat n × Option (Fin n × Fin n)

def passData {n : ℕ} (δ : ℚ) (G : QMat n) : PassData n :=
  (readTable (sweep δ G).cols, (sweep δ G).violation)

theorem passData_succ {n : ℕ} (δ : ℚ) (G : QMat (n+1)) :
    let s := passData δ (DLog.Kannan.project G)
    let c := corrections (coefficients G) s.1
    passData δ G = (extend c s.1, firstViolation δ G c s.2) := by
  simp only [passData, sweep, DLog.FastMatrix.tabulate_eq, DLog.RationalLLL.read_store,
    lll_project_eq]

namespace Program

variable {I : Type} {X : I → Tree} {r : I → ℕ} {δ : I → ℚ}
    {G : ∀ i, QMat (r i+1)} {M : ∀ i, ZMat (r i)} {C : ∀ i, Vector ℤ (r i)}

theorem vec_cons {A : I → Type} [∀ i, Pack (A i)] {x : ∀ i, A i}
    {v : ∀ i, Fin (r i) → A i} (hx : P X x) (hv : P X v) :
    P X (fun i => Matrix.vecCons (x i) (v i)) := by
  have ht : P X (fun i => List.ofFn (v i)) := hv
  apply (hx.cons ht).of_encode
  intro i
  change encode (x i :: List.ofFn (v i)) = encode (List.ofFn (vecCons (x i) (v i)))
  rw [List.ofFn_succ]
  rfl

theorem extend_program (hr : P X r) (hs : Small X r)
    (hc : P X (fun i => (C i).get)) (hm : P X M) :
    P X (fun i => extend (C i) (M i)) := by
  have htail : P X (fun i => (fun j : Fin (r i) => vecCons 0 (M i j))) := by
    refine fin_vec hr hs ?_
    intro J Y σ hσ j hj
    have ht : P Y (fun t => M (σ t) (j t)) := by
      apply fin_vec (hr.pull hσ) (hs.pull hσ)
      intro L Z τ hτ u hu
      exact fin_matrix_entries hm (hσ.trans hτ) (hj.pull hτ) hu
    exact vec_cons (P.const Y (0:ℤ)) ht
  exact vec_cons (vec_cons (P.const X (1:ℤ)) hc) htail

theorem coefficients_program (hG : P X G) :
    PF X (fun i => (coefficients (G i)).get) := by
  intro J Y σ hσ j hj
  have hz := zero Y (fun t => r (σ t))
  apply ((fin_matrix_entries hG hσ hz (fsucc hj)).qdiv (fin_matrix_entries hG hσ hz hz)).congr
  intro t
  simp only [coefficients, DLog.FastMatrix.get_ofFn]

theorem corrections_program (hr : P X r) (hs : Small X r) (hG : P X G) (hM : P X M) :
    P X (fun i => (corrections (coefficients (G i)) (M i)).get) := by
  refine fin_vec hr hs ?_
  intro J Y σ hσ j hj
  have hsum : P Y (fun t => ∑ l, (coefficients (G (σ t))).get l * (M (σ t) l (j t) : ℚ)) := by
    apply (hr.pull hσ).qsumFin (hs.pull hσ)
    intro L Z τ hτ k hk
    exact (coefficients_program hG (hσ.trans hτ) hk).qmul
      (fin_matrix_entries hM (hσ.trans hτ) hk (hj.pull hτ)).qint
  apply (hsum.qadd (P.const Y (1/2:ℚ))).qfloor.ineg.congr
  intro t
  simp only [DLog.RationalLLL.corrections_apply, round_eq]

private theorem violation_pos {m : ℕ} (δ : ℚ) (G : QMat (m+1)) (C : Vector ℤ m)
    (v : Option (Fin m × Fin m)) (hm : 0 < m) :
    let j : Fin m := ⟨0, hm⟩
    let z : ℚ := C.get j
    firstViolation δ G C v =
      if G j.succ j.succ + z * (2 * G 0 j.succ + z * G 0 0) < δ * G 0 0 then some (0, j.succ)
      else v.map (fun p => (p.1.succ, p.2.succ)) := by
  cases m with
  | zero => omega
  | succ m => rfl

private theorem violation_zero {m : ℕ} (δ : ℚ) (G : QMat (m+1)) (C : Vector ℤ m)
    (v : Option (Fin m × Fin m)) (hm : m = 0) : firstViolation δ G C v = none := by
  subst m
  rfl

theorem violation_program (hr : P X r) (hd : P X δ) (hG : P X G)
    (hc : P X (fun i => (C i).get)) {v : ∀ i, Option (Fin (r i) × Fin (r i))} (hv : P X v) :
    P X (fun i => firstViolation (δ i) (G i) (C i) (v i)) := by
  apply ((P.const X 0).nlt hr).boolCases
  · intro J Y σ hσ hm
    let j := fun t => (⟨0, of_decide_eq_true (hm t)⟩ : Fin (r (σ t)))
    have hj : P Y j := P.const Y (0:ℕ)
    have hz := (fin_entry (hc.pull hσ) hj).qint
    have ho := zero Y (fun t => r (σ t))
    have h00 := fin_matrix_entries hG hσ ho ho
    have h01 := fin_matrix_entries hG hσ ho (fsucc hj)
    have h11 := fin_matrix_entries hG hσ (fsucc hj) (fsucc hj)
    have hb := h11.qadd (hz.qmul (((P.const Y (2:ℚ)).qmul h01).qadd (hz.qmul h00)))
    have htest := hb.qlt ((hd.pull hσ).qmul h00)
    have hn : P Y (fun t => (v (σ t)).map fun p => (p.1.succ, p.2.succ)) := by
      apply (hv.pull hσ).optionMap
      intro L Z τ _ p hp
      exact (fsucc hp.fst).pair (fsucc hp.snd)
    apply (htest.ite (ho.pair (fsucc hj)).some hn).congr
    intro t
    exact (violation_pos _ _ _ _ (of_decide_eq_true (hm t))).symm
  · intro J Y σ _ hm
    apply (P.none Y (fun t => Fin (r (σ t)+1) × Fin (r (σ t)+1))).congr
    intro t
    have he : r (σ t) = 0 := Nat.eq_zero_of_not_pos (of_decide_eq_false (hm t))
    exact (violation_zero _ _ _ _ he).symm

theorem pass_step (hr : P X r) (hs : Small X r) (hd : P X δ) (hG : P X G)
    (hp : P X (fun i => passData (δ i) (DLog.Kannan.project (G i)))) :
    P X (fun i => passData (δ i) (G i)) := by
  have hc := corrections_program hr hs hG hp.fst
  have he := extend_program hr hs hc hp.fst
  have hv := violation_program hr hd hG hc hp.snd
  exact (he.pair hv).congr fun i => (passData_succ _ _).symm

end Program
end ECSolve.HKZ
