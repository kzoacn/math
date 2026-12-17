import ECSolve.ShortestFinish
import ECSolve.DetPoly

/-!
# Uniform binary programs for the measured shortest-vector search

For an explicitly encoded valid rational Gram matrix, a polynomial bound
on the number of visited nodes suffices. The program returns both the
integral vector and the exact count. The entrywise forms also accept a
rank program and a numerical bound on the rank.
-/

namespace ECSolve.Shortest

open DLog ECSolve.TraceCRT.BinaryPT ECSolve.Integral.Program
open DLog.RationalGeometry (QMat)

variable {I : Type} {X : I → Tree} {r : I → ℕ} {G : ∀ i, QMat (r i + 1)}

theorem rows_packed {n : I → ℕ} {M : ∀ i, QMat (n i)} (hM : P X M) :
    P X (fun i => rows (M i)) := by
  obtain ⟨hn,hs⟩ := Det.packed_rank hM
  unfold rows
  refine hn.ofFn hs ?_
  intro J Y σ h k hk
  have ht : Small Y (fun j => (k j).val + 1) := (hs.pull h).mono fun j => (k j).isLt
  have hp := hk.finVal.succ
  have hb : P Y (fun j => leading (M (σ j)) (k j)) := by
    refine fin_matrix hp ht hp ht ?_
    intro L Z τ h' a b ha hb
    have hu : P Z (fun t => (a t).castLE (k (τ t)).isLt) := ha
    have hv : P Z (fun t => (b t).castLE (k (τ t)).isLt) := hb
    exact fin_matrix_entry (hM.pull (h.trans h')) hu hv
  have hi := Det.qinv_packed hb
  have hl : P Y (fun j => Fin.last (k j).val) := hk.finVal
  refine hp.ofFn ht ?_
  intro L Z τ h' a ha
  simp only [lastRow, RationalGeometry.inverse_eq]
  exact fin_matrix_entry (hi.pull h') (hl.pull h') ha

/-- The caller only needs the Gram table, its validity, and a visit bound. -/
theorem measured_packed (hG : P X G) (hv : ∀ i, GramMatrix.Valid (G i))
    (hn : Small X (fun i => QuasiNodes.nodes (G i))) :
    P X (fun i => MeasuredShortest.search (G i)) := by
  obtain ⟨hr,hs⟩ := Det.packed_rank hG
  exact Program.fromRows hr.pred hs.pred hG (rows_packed hG) hv hn

theorem measured_small (hr : P X r) (hs : Small X r)
    (hG : PF₂ X (fun i x y => G i x y)) (hv : ∀ i, GramMatrix.Valid (G i))
    (hn : Small X (fun i => QuasiNodes.nodes (G i))) :
    P X (fun i => MeasuredShortest.search (G i)) :=
  measured_packed (fin_matrix hr.succ hs.succ hr.succ hs.succ hG) hv hn

theorem search_small (hr : P X r) (hs : Small X r)
    (hG : PF₂ X (fun i x y => G i x y)) (hv : ∀ i, GramMatrix.Valid (G i))
    (hn : Small X (fun i => QuasiNodes.nodes (G i))) :
    PF X (fun i => GramShortest.search (G i)) := by
  apply fin_entries
  exact (measured_small hr hs hG hv hn).fst.congr fun i => by rw [MeasuredShortest.search_eq]

theorem count_small (hr : P X r) (hs : Small X r)
    (hG : PF₂ X (fun i x y => G i x y)) (hv : ∀ i, GramMatrix.Valid (G i))
    (hn : Small X (fun i => QuasiNodes.nodes (G i))) :
    P X (fun i => (MeasuredShortest.search (G i)).2) :=
  (measured_small hr hs hG hv hn).snd

private theorem rank_small (hs : Small X (fun i => (r i + 1 + 2)^(r i + 1 + 1))) :
    Small X r :=
  hs.mono fun _ => (Nat.le_add_right _ 3).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

theorem measuredSearch (hr : P X r)
    (hs : Small X (fun i => (r i + 1 + 2)^(r i + 1 + 1)))
    (hG : PF₂ X (fun i x y => G i x y)) (hv : ∀ i, GramMatrix.Valid (G i))
    (hn : Small X (fun i => QuasiNodes.nodes (G i))) :
    P X (fun i => (List.ofFn (MeasuredShortest.search (G i)).1,
        (MeasuredShortest.search (G i)).2)) :=
  measured_small hr (rank_small hs) hG hv hn

theorem search (hr : P X r)
    (hs : Small X (fun i => (r i + 1 + 2)^(r i + 1 + 1)))
    (hG : PF₂ X (fun i x y => G i x y)) (hv : ∀ i, GramMatrix.Valid (G i))
    (hn : Small X (fun i => QuasiNodes.nodes (G i))) :
    PF X (fun i => GramShortest.search (G i)) :=
  search_small hr (rank_small hs) hG hv hn

theorem count (hr : P X r)
    (hs : Small X (fun i => (r i + 1 + 2)^(r i + 1 + 1)))
    (hG : PF₂ X (fun i x y => G i x y)) (hv : ∀ i, GramMatrix.Valid (G i))
    (hn : Small X (fun i => QuasiNodes.nodes (G i))) :
    P X (fun i => (MeasuredShortest.search (G i)).2) :=
  count_small hr (rank_small hs) hG hv hn

end ECSolve.Shortest
