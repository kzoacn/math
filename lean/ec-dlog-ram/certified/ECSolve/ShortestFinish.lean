import ECSolve.ShortestProgram

/-!
# The incumbent and node registers

The final scan performs exactly the strict comparison in
`DLog.GramShortest.consider`. The incoming first unit vector survives all
ties. The running incumbent is always the seed or a member of the scanned
prefix, so its code is bounded by the table being scanned.
-/

namespace ECSolve.Shortest.Program

open DLog DLog.GramShortest DLog.RationalCenters
open DLog.RationalGeometry (QMat)
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral.Program

variable {I : Type} {X : I → Tree} {n : I → ℕ} {G : ∀ i, QMat (n i)}
  {z b : I → List ℤ}

theorem unitVector (X : I → Tree) (n : I → ℕ) :
    PF X (fun i => first (n i)) := by
  intro J Y σ _ a ha
  exact (ha.finVal.eq (P.const Y 0)).ite (P.const Y (1 : ℤ)) (P.const Y (0 : ℤ))

theorem readVector (n : I → ℕ) (hz : P X z) :
    PF X (fun i => vector (n i) (z i)) := by
  intro J Y σ h a ha
  exact ((hz.pull h).get? ha.finVal).getD (P.const Y (0 : ℤ))

theorem readPacked (hn : P X n) (hs : Small X n) (hz : P X z) :
    P X (fun i => vector (n i) (z i)) :=
  fin_vec hn hs (readVector n hz)

theorem normValue (hn : P X n) (hs : Small X n) (hG : P X G)
    {x : ∀ i, Fin (n i) → ℤ} (hx : PF X x) :
    P X (fun i => normSq (G i) (x i)) := by
  simp only [normSq, dotProduct, Matrix.mulVec]
  refine hn.qsumFin hs ?_
  intro J Y σ h a ha
  refine (hx h ha).qint.qmul ((hn.pull h).qsumFin (hs.pull h) ?_)
  intro L Z τ h' b hb
  have hu := h.trans h'
  exact (fin_matrix_entry (hG.pull hu) (ha.pull h') hb).qmul (hx hu hb).qint

theorem considerValue (hn : P X n) (hs : Small X n) (hG : P X G)
    (hz : P X z) (hb : P X b) :
    P X (fun i => consider (G i) (z i) (b i)) := by
  have hv := readPacked hn hs hz
  have h0 : P X (fun i => (0 : Fin (n i) → ℤ)) :=
    fin_vec hn hs (fun {_ Y _} _ {_} _ => P.const Y (0 : ℤ))
  have hlt := (normValue (x := fun i => vector (n i) (z i)) hn hs hG (readVector n hz)).qlt
    (normValue (x := fun i => vector (n i) (b i)) hn hs hG (readVector n hb))
  have ht : P X (fun i => decide (vector (n i) (z i) ≠ 0 ∧
      normSq (G i) (vector (n i) (z i)) < normSq (G i) (vector (n i) (b i)))) :=
    ((hv.eq h0).bnot.band hlt).congr fun i => by simp [ne_eq]
  exact ht.ite hz hb

private theorem incumbent_mem {d : ℕ} (M : QMat d) (xs : List (List ℤ)) (u : List ℤ) :
    xs.foldl (fun w z => consider M z w) u ∈ u :: xs := by
  induction xs generalizing u with
  | nil => exact List.mem_cons_self
  | cons z xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp (ih (consider M z u)) with he | hm
    · rw [he]
      simp only [consider]
      split <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)

theorem select (hn : P X n) (hs : Small X n) (hG : P X G)
    {xs : I → List (List ℤ)} (hxs : P X xs) (hb : P X b) :
    P X (fun i => (xs i).foldl (fun u z => consider (G i) z u) (b i)) := by
  refine hxs.foldl hb ?_ ?_
  · intro J Y σ h u z hu hz
    exact considerValue (hn.pull h) (hs.pull h) (hG.pull h) hz hu
  · obtain ⟨k,hk⟩ := (hb.cons hxs).width
    refine ⟨k, fun i j _ => (width_encode_of_mem ?_).trans (hk i)⟩
    rcases List.mem_cons.mp (incumbent_mem (G i) ((xs i).take j) (b i)) with he | hm
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem _ (List.mem_of_mem_take hm)

private theorem finish_eq {r : ℕ} (M : QMat (r + 1)) :
    let B := normSq M (first (r + 1))
    let xs := level (center M) (blockSq M) B (blockSq M).length
    let best := xs.foldl (fun u z => consider M z u) (List.ofFn (first (r + 1)))
    (vector (r + 1) best, spent (center M) (blockSq M) B (blockSq M).length + xs.length) =
      MeasuredShortest.search M := by
  dsimp only
  rw [MeasuredShortest.search_eq, final_fold, nodes_eq]
  rfl

/-- Both output registers are computable from the Gram and inverse-row tables. -/
theorem fromRows {r : I → ℕ} {M : ∀ i, QMat (r i + 1)} (hr : P X r) (hs : Small X r)
    (hM : P X M) (hrows : P X (fun i => rows (M i))) (hg : ∀ i, GramMatrix.Valid (M i))
    (hN : Small X (fun i => QuasiNodes.nodes (M i))) :
    P X (fun i => MeasuredShortest.search (M i)) := by
  let d (i) := r i + 1
  have hb : P X (fun i => normSq (M i) (first (d i))) :=
    normValue hr.succ hs.succ hM (unitVector X d)
  have hf := frontier hr.succ hs.succ hM hrows hb hg (fun i => budget_bound (M i)) hN
  have hu := select hr.succ hs.succ hM hf.fst (hr.succ.ofFn (f := fun i => first (d i)) hs.succ (unitVector X d))
  have hv := readPacked hr.succ hs.succ hu
  exact (hv.pair (hf.snd.nadd hf.fst.length)).congr fun i => finish_eq (M i)

end ECSolve.Shortest.Program
