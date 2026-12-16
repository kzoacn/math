import ECSolve.IntegralWeight
import ECSolve.IntegralRatList
import ECSolve.ScalarLists

/-!
# Binary programs for the univariate quadrature weights

The compiled state is a list of signed binary integers. The equality
with the array recurrence identifies each suffix of the fold, so its
width is bounded by the proved integer row estimate.
-/

namespace ECSolve.Integral.Program

open Finset ECSolve.TraceCRT.BinaryPT ECSolve.Scalar

variable {I : Type} {X : I → Tree} {D : I → ℕ}

theorem factorial (hn : P X D) (hs : Small X D) : P X (fun i => (D i).factorial) := by
  have ht := hn.tabulate (g := fun _ j => j+1) hs (fun {_ _ _} _ {_} _ hj => hj.succ)
  apply (list_nprod ht).congr
  intro i
  rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range,
    Nat.factorial_eq_prod_range_add_one]

def initial (n : ℕ) : List ℤ :=
  List.ofFn fun k : Fin (n+1) => (((n+1).factorial / (k.val+1) : ℕ) : ℤ)

def next (n : ℕ) (j : Fin (n+1)) (a : List ℤ) : List ℤ :=
  List.ofFn fun k : Fin (n+1) =>
    ((n+1 : ℕ) : ℤ) * a[k.val+1]?.getD 0 - (j.val : ℤ) * a[k.val]?.getD 0

theorem fold_eq {n : ℕ} (l : List (Fin (n+1))) :
    l.foldr (next n) (initial n) = (row n l).toList := by
  induction l with
  | nil => rw [List.foldr_nil, initial, row, Array.toList_ofFn]
  | cons j l ih =>
    simp only [List.foldr_cons, ih, next, Array.getElem?_toList, row, Array.toList_ofFn, read]

theorem row_width {n : ℕ} (l : List (Fin (n+1))) (hl : l.length ≤ n) :
    (encode (row n l).toList).width ≤ (n+1)*(rowBits n n+5+1)+1 := by
  have h (z : ℤ) (hz : z ∈ (row n l).toList) : (encode z).width ≤ rowBits n n+5 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    have hr : read (row n l) i = (row n l).toList[i] := by
      rw [read, ← Array.getElem?_toList, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [← hr]
    exact width_int_of_bound ((row_size_bound _ _).trans
      (pow_le_pow_right₀ (by norm_num) (rowBits_mono hl)))
  simpa only [Array.length_toList, row_size] using width_encode_list_le _ h

theorem row_small (hs : Small X D) :
    Small X (fun i => (D i+1)*(rowBits (D i) (D i)+5+1)+1) := by
  have hr := (hs.succ.mul hs.succ).add (hs.succ.succ.mul hs)
  exact (hs.succ.mul (hr.add (Small.const X 5)).succ).succ

theorem start_program (hn : P X D) (hs : Small X D) : P X (fun i => initial (D i)) := by
  unfold initial
  refine hn.succ.ofFn hs.succ ?_
  intro J Y σ he k hk
  exact (((factorial hn.succ hs.succ).pull he).ndiv hk.finVal.succ).intCast

theorem step_program (hn : P X D) (hs : Small X D) :
    PF₂ X (fun i => next (D i)) := by
  intro J Y σ he j a hj ha
  unfold next
  refine (hn.succ.pull he).ofFn (hs.succ.pull he) ?_
  intro L Z τ ht k hk
  have hz := P.const Z (0 : ℤ)
  have hp := ((ha.pull ht).get? hk.finVal.succ).getD hz
  have hq := ((ha.pull ht).get? hk.finVal).getD hz
  exact ((hn.succ.intCast.pull (he.trans ht)).imul hp).isub
    ((hj.finVal.intCast.pull ht).imul hq)

theorem rows (hn : P X D) (hs : Small X D) {l : ∀ i, List (Fin (D i+1))}
    (hl : P X l) (hb : ∀ i, (l i).length ≤ D i) :
    P X (fun i => (row (D i) (l i)).toList) := by
  apply (hl.foldr (f := fun i => next (D i)) (start_program hn hs)
    (fun {_ _ _} h {_ _} hj ha => step_program hn hs h hj ha) ?_).congr
  · exact fun _ => fold_eq _
  · obtain ⟨k,hk⟩ := row_small hs
    refine ⟨k, fun i j _ => ?_⟩
    rw [fold_eq]
    exact (row_width _ (by rw [List.length_drop]; exact (Nat.sub_le _ _).trans (hb i))).trans
      (hk i)

variable {j : ∀ i, Fin (D i+1)}

theorem others_program (hn : P X D) (hs : Small X D) (hj : P X j) :
    P X (fun i => others (j i)) := by
  have fit : P X (fun i => (List.finRange (D i+1)).filter (fun x => x != j i)) := by
    refine (hn.succ.finRange hs.succ).filter ?_
    intro J Y σ he x _ hx
    exact (hx.eq (hj.pull he)).bnot.congr fun t => by
      by_cases h : x t = j (σ t) <;> simp [h]
  exact fit.congr fun _ => ((List.nodup_finRange _).erase_eq_filter _).symm

theorem gap_program (hn : P X D) (hs : Small X D) (hj : P X j) :
    P X (fun i => gap (j i)) := by
  have fit : P X (fun i => (others (j i)).map (fun k =>
      ((j i).val : ℤ) - (k.val : ℤ))) := by
    refine (others_program hn hs hj).map ?_
    intro J Y σ he k _ hk
    exact (hj.finVal.intCast.pull he).isub hk.finVal.intCast
  apply (list_iprod fit).congr
  intro i
  have hd : (others (j i)).Nodup := (List.nodup_finRange _).erase _
  rw [← List.prod_toFinset _ hd, others_toFinset, gap]

theorem node_program (hn : P X D) (hj : P X j) : P X (fun i => node (j i)) :=
  hj.finVal.qnat.qdiv hn.succ.qnat

theorem weight_program (hn : P X D) (hs : Small X D) (hj : P X j) :
    P X (fun i => weight (j i)) := by
  have hr := rows hn hs (others_program hn hs hj) (fun _ => (others_length _).le)
  have hz := (hr.get? (P.const X 0)).getD (P.const X (0 : ℤ))
  apply ((hz.qint.qdiv (factorial hn.succ hs.succ).qnat).qdiv
    (gap_program hn hs hj).qint).congr
  intro i
  rw [weight, read, Array.getElem?_toList]

end ECSolve.Integral.Program
