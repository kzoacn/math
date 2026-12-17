import ECSolve.ShortestHeight
import ECSolve.TraceCRTScale

/-!
# Binary programs for rational frontiers

A single iteration expands every prefix of the current length in descending
coefficient order. The programs recover the available energy directly from
the prefix and the table of inverse rows. Neither the node count nor a
bound on the number of children is supplied as an input register.
-/

namespace ECSolve.Shortest.Program

open DLog DLog.RationalCenters
open DLog.RationalGeometry (QMat)
open DLog.ExactBall (rationalState rationalVisits)
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral ECSolve.Integral.Program

variable {I : Type} {X : I → Tree} {n : I → ℕ} {G : ∀ i, QMat (n i)}
  {z : I → List ℤ} {k : ∀ i, Fin (n i)} {B : I → ℚ}

theorem row (hr : P X (fun i => rows (G i))) (hk : P X k)
    {a : ∀ i, Fin ((k i).val + 1)} (ha : P X a) :
    P X (fun i => lastRow (G i) (k i) (a i)) := by
  have h := P.ofFn_entries (f := fun i j => List.ofFn (lastRow (G i) j)) hr (.self X) hk
  exact P.ofFn_entries (f := fun i => lastRow (G i) (k i)) h (.self X) ha

theorem squares (hn : P X n) (hs : Small X n) (hr : P X (fun i => rows (G i))) :
    P X (fun i => blockSq (G i)) := by
  refine ((hn.ofFn hs (f := fun i => squared (G i)) ?_).reverse).congr
    fun i => (squares_eq _).symm
  intro J Y σ h k hk
  have hl : P Y (fun j => Fin.last (k j).val) := hk.finVal
  exact (row (hr.pull h) hk hl).qinv

theorem shiftValue (hG : P X G) (hk : P X k)
    {a : ∀ i, Fin ((k i).val + 1)} (ha : P X a) (hz : P X z)
    (he : ∀ i, (k i).val + 1 + (z i).length = n i) :
    P X (fun i => shift (G i) (k i) (a i) (z i)) := by
  unfold shift
  refine hz.length.qsumRange hz.length_small ?_
  intro J Y σ h j hj hp
  have ht (t : J) : (k (σ t)).val + 1 + j t < n (σ t) := by
    have := he (σ t)
    have := hj t
    omega
  have hu : P Y (fun t => (a (σ t)).castLE (k (σ t)).isLt) := ha.pull h
  have hv := (((hk.pull h).finVal.succ.nadd hp).finMk ht)
  have hc := fin_matrix_entry (hG.pull h) hu hv
  refine (hc.qmul ((hz.pull h).listGetD hp (P.const Y (0 : ℤ))).qint).congr ?_
  intro t
  rw [column, dif_pos (ht t)]

theorem centerValue (hn : P X n) (hs : Small X n) (hG : P X G)
    (hr : P X (fun i => rows (G i))) (hz : P X z) (hl : ∀ i, (z i).length < n i) :
    P X (fun i => center (G i) (z i)) := by
  let t : ∀ i, Fin (n i) :=
    fun i => ⟨n i - ((z i).length + 1), by have := hl i; omega⟩
  have ht : P X t := hn.nsub hz.length.succ
  have he (i) : (t i).val + 1 + (z i).length = n i := by
    have := hl i
    dsimp [t]
    omega
  have hs' : Small X (fun i => (t i).val + 1) := hs.mono fun i => (t i).isLt
  refine (ht.finVal.succ.qsumFin hs' (f := fun i j =>
    lastRow (G i) (t i) j * shift (G i) (t i) j (z i)) ?_).qneg.congr
    fun i => (center_eq _ _ _ (he i)).symm
  intro J Y σ h a ha
  exact (row (hr.pull h) (ht.pull h) ha).qmul
    (shiftValue (hG.pull h) (ht.pull h) ha (hz.pull h) (fun j => he (σ j)))

theorem state (hn : P X n) (hs : Small X n) (hG : P X G)
    (hr : P X (fun i => rows (G i))) (hB : P X B) (hz : P X z)
    (hl : ∀ i, (z i).length ≤ n i) :
    P X (fun i => rationalState (center (G i)) (blockSq (G i)) (B i) (z i)) := by
  have hsq := squares hn hs hr
  have hsum : P X (fun i => ∑ j ∈ Finset.range (z i).length,
      contribution (center (G i)) (blockSq (G i)) (z i) j) := by
    refine hz.length.qsumRange hz.length_small ?_
    intro J Y σ h j hj hp
    have hc := centerValue (hn.pull h) (hs.pull h) (hG.pull h) (hr.pull h)
      ((hz.pull h).drop hp.succ) (fun t => by
        rw [List.length_drop]
        have := hl (σ t)
        have := hj t
        omega)
    have hq := (hsq.pull h).listGetD ((hz.pull h).length.nsub hp.succ) (P.const Y (0 : ℚ))
    have ha := ((hz.pull h).listGetD hp (P.const Y (0 : ℤ))).qint
    exact hq.qmul ((ha.qsub hc).qpow (P.const Y 2) (Small.const Y 2))
  exact ((hsq.drop hz.length).pair (hB.qsub hsum)).congr fun i =>
    (state_eq _ _ _ _ (by rw [squares_length]; exact hl i)).symm

theorem endpoints {x q E : I → ℚ} (hx : P X x) (hq : P X q) (hE : P X E) :
    P X (fun i => GramShortest.bounds (x i) (q i) (E i)) := by
  have hd := hx.qden.qnat.qpow (P.const X 2) (Small.const X 2)
  have hm := (((hE.qdiv hq).qmul hd).qfloor.itoNat.congr
    (fun i => Int.floor_toNat (E i / q i * ((x i).den : ℚ)^2))).nsqrt.intCast
  have hlo := ((hm.isub hx.qnum).idivNat hx.qden).ineg
  have hhi := (hm.iadd hx.qnum).idivNat hx.qden
  have hcount := ((hhi.iadd (P.const X (1 : ℤ))).isub hlo).itoNat
  exact (hE.qlt (P.const X (0 : ℚ))).ite (P.const X ((0 : ℤ), (0 : ℕ))) (hlo.pair hcount)

theorem branch (hn : P X n) (hs : Small X n) (hG : P X G)
    (hr : P X (fun i => rows (G i))) (hB : P X B) (hz : P X z)
    (hl : ∀ i, (z i).length < n i)
    (hc : Small X (fun i => (interval (center (G i)) (blockSq (G i)) (B i) (z i)).2)) :
    P X (fun i => children (center (G i)) (blockSq (G i)) (B i) (z i)) := by
  have hst := state hn hs hG hr hB hz fun i => (hl i).le
  have hp := endpoints (centerValue hn hs hG hr hz hl) (hst.fst.headD (P.const X (0 : ℚ))) hst.snd
  unfold children
  refine (hp.snd.range hc).reverse.map ?_
  intro J Y σ h j _ hj
  exact ((hp.fst.pull h).iadd hj.intCast).cons (hz.pull h)

theorem frontier (hn : P X n) (hs : Small X n) (hG : P X G)
    (hr : P X (fun i => rows (G i))) (hB : P X B) (hg : ∀ i, GramMatrix.Valid (G i))
    (hb : ∀ i, B i ≤ (2 : ℚ)^dataWidth (G i))
    (hN : Small X (fun i => rationalVisits (center (G i)) (blockSq (G i)) (B i))) :
    P X (fun i =>
      (level (center (G i)) (blockSq (G i)) (B i) (blockSq (G i)).length,
        spent (center (G i)) (blockSq (G i)) (B i) (blockSq (G i)).length)) := by
  let st (i : I) (j : ℕ) := (level (center (G i)) (blockSq (G i)) (B i) j,
    spent (center (G i)) (blockSq (G i)) (B i) j)
  have hsq := squares hn hs hr
  refine hsq.length.loop hsq.length_small st ?_ ?_ ?_
  · have hd : Small X (fun i => dataWidth (G i)) := hG.width.max hr.width
    have ht : Small X (fun i => stepBits (n i) (dataWidth (G i))) :=
      (hs.add (hd.add (hs.add hd))).succ
    have hv := vectorWidth_small hs ((hs.mul ht).add (Small.const X 5))
    obtain ⟨k,hk⟩ := ((vectorWidth_small hN hv).add hN.succ).succ
    exact ⟨k, fun i j hj => (frontier_width (hg i) (hb i) hj).trans (hk i)⟩
  · exact P.const X ([([] : List ℤ)], (0 : ℕ))
  · intro J Y σ h j hj _ hp
    have hcnt := hp.snd.nadd hp.fst.length
    refine P.pair (hp.fst.flatMap (f := fun t =>
      children (center (G (σ t))) (blockSq (G (σ t))) (B (σ t))) ?_) hcnt
    intro L Z τ h' a hm ha
    have hu := h.trans h'
    refine branch (hn.pull hu) (hs.pull hu) (hG.pull hu) (hr.pull hu)
      (hB.pull hu) ha ?_ ?_
    · intro s
      rw [← squares_length (G (σ (τ s)))]
      exact (level_length _ _ _ (hm s)).trans_lt (hj (τ s))
    · exact (hN.pull hu).mono fun s => interval_count_le _ _ _ (hj (τ s)) (hm s)

end ECSolve.Shortest.Program
