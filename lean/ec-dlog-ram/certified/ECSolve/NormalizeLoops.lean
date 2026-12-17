import ECSolve.NormalizeReplay
import ECSolve.TraceCRTLists

/-!
# Binary programs for the adaptive search loops

The prefix tests are supplied through the closure rule PF. Each of the
three loops has a binary-width bound on its complete state, including
the chronological list of endpoints.
-/

namespace ECSolve.Normalize.Bits
open ECSolve.TraceCRT.BinaryPT ECIdentity.Search Replay

instance : Pack Transcript :=
  ⟨fun t => encode (t.growth,t.refinement,t.period,t.target,t.result)⟩

instance : Pack Driver.Request :=
  ⟨fun q => match q with
    | .base n => encode (false,n)
    | .mark n => encode (true,n)⟩

variable {I : Type} {X : I → Tree} {m n b : I → ℕ} {test order mark : I → ℕ → Bool}

theorem endpoint_width {xs : List ℕ} {m n : ℕ} (hl : xs.length ≤ n)
    (hb : ∀ u ∈ xs, u ≤ m) : (encode xs).width ≤ n * (m.size + 2) + 1 := by
  have hw (u : ℕ) (hu : u ∈ xs) : (encode u).width ≤ m.size + 1 :=
    Nat.succ_le_succ (Nat.size_le_size (hb u hu))
  exact (width_encode_list_le xs hw).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ hl))

theorem growth_program (hm : P X m) (hn : P X n) (hs : Small X n) (hf : PF X test) :
    P X (fun i => growth (m i) (test i) (n i)) := by
  refine hn.loop hs (fun i j => growth (m i) (test i) j) ?_
    (P.const X ((false,0,[]) : Growing)) ?_
  · have hw := (hs.mul hm.bitSize.succ.succ).succ
    obtain ⟨k,hk⟩ := ((Small.const X 2).add (hm.bitSize.succ.add hw).succ).succ
    refine ⟨k,fun i j hj => le_trans ?_ (hk i)⟩
    have hg := growth_bound (test i) (m i) j
    apply Nat.succ_le_succ
    apply Nat.add_le_add
    · rw [width_encode_bool]
      exact Nat.succ_le_succ (Bool.toNat_le _)
    exact Nat.succ_le_succ (Nat.add_le_add (Nat.succ_le_succ (Nat.size_le_size hg.1))
      (endpoint_width (hg.2.1.trans hj) hg.2.2))
  intro J Y σ s j hj hj' state
  have sj : Small Y j := (hs.pull s).mono (fun t => (hj t).le)
  have hu := ((P.const Y 2).npow hj' sj).nmin (hm.pull s)
  have hb := hf s hu
  exact state.fst.bite state (hb.pair (hu.pair (state.snd.snd.append hu.singleton)))

theorem cut_program (hb : P X b) (hn : P X n) (hs : Small X n) (hf : PF X test) :
    P X (fun i => cut (test i) (b i) (n i)) := by
  refine hn.loop hs (fun i j => cut (test i) (b i) j) ?_
    ((P.const X 0).pair (hb.pair (P.const X ([] : List ℕ)))) ?_
  · have hw := (hs.mul hb.bitSize.succ.succ).succ
    obtain ⟨k,hk⟩ := (hb.bitSize.succ.add (hb.bitSize.succ.add hw).succ).succ
    refine ⟨k,fun i j hj => le_trans ?_ (hk i)⟩
    have hc := cut_bound (test i) (b i) j
    exact Nat.succ_le_succ (Nat.add_le_add
      (Nat.succ_le_succ (Nat.size_le_size hc.1))
      (Nat.succ_le_succ (Nat.add_le_add
        (Nat.succ_le_succ (Nat.size_le_size hc.2.1))
        (endpoint_width (hc.2.2.1.trans hj) hc.2.2.2))))
  intro J Y σ s j _ _ state
  have hu := (state.fst.nadd state.snd.fst).ndiv (P.const Y 2)
  have hit := hf s hu
  have hlog := state.snd.snd.append hu.singleton
  have lo := state.fst.pair (hu.pair hlog)
  have hi := hu.pair (state.snd.fst.pair hlog)
  exact (state.fst.succ.nlt state.snd.fst).ite (hit.bite lo hi) state

theorem target_program (hb : P X b) (hn : P X n) (hs : Small X n) (hf : PF X test) :
    P X (fun i => Replay.target (test i) (n i) (b i)) := by
  have hc := cut_program hb hn hs hf
  exact (hf.apply hb).bite ((hb.cons hc.snd.snd).pair hc.fst.some)
    (hb.singleton.pair (P.const X (none : Option ℕ)))

theorem replay_program (hm : P X m) (ho : PF X order) (ht : PF X mark) :
    P X (fun i => Replay.run (m i) (order i) (mark i)) := by
  have hg := growth_program hm hm.clog_two.succ hm.small_clog_two.succ ho
  have hb := cut_program hg.snd.fst hm.clog_two hm.small_clog_two ho
  have hz := target_program hb.fst.succ hm.clog_two hm.small_clog_two ht
  exact hg.snd.snd.pair (hb.snd.snd.pair (hb.fst.succ.pair hz))

theorem transcript {t : I → Transcript} (h : P X t) :
    P X (fun i => ((t i).growth,(t i).refinement,(t i).period,(t i).target,(t i).result)) := h

theorem calls {t : I → Transcript} (h : P X t) :
    P X (fun i => Driver.calls (t i)) := by
  have ht := transcript h
  have ho : PF X (fun _ => Driver.positive) :=
    fun {_ Y _} _ {_} hu => (P.const Y false).pair hu.succ
  have hm : PF X (fun _ => Driver.Request.mark) :=
    fun {_ Y _} _ {_} hu => (P.const Y true).pair hu
  have hg := ht.fst.map (f := fun _ => Driver.positive) (fun {_ _ _} s {_} _ hu => ho s hu)
  have hb := ht.snd.fst.map (f := fun _ => Driver.positive) (fun {_ _ _} s {_} _ hu => ho s hu)
  have hz := ht.snd.snd.snd.fst.map (f := fun _ => Driver.Request.mark) (fun {_ _ _} s {_} _ hu => hm s hu)
  exact (P.const X (Driver.Request.base 1)).cons (hg.append (hb.append hz))

end ECSolve.Normalize.Bits
