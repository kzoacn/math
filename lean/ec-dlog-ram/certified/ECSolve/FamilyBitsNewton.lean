import ECSolve.FamilyNewton
import ECSolve.JetCompute

/-!
# Binary computation of the quadratic lift

The loop carries exactly two lists of at most k+1 field elements. Width
bounds cover every intermediate state using the field encoding bound.
-/

namespace ECSolve.Family.Bits

open TraceCRT.BinaryPT Jet

variable {I : Type} {X : I → Tree} {K : I → Type}
    [∀ i, Field (K i)] [∀ i, Pack (K i)] {k : I → ℕ}

theorem two (hK : PField X K) : P X (fun i => (2 : K i)) :=
  (hK.add hK.one hK.one).congr (fun _ => one_add_one_eq_two)

theorem solve {l n : ∀ i, Cell (K i) (k i)} {a : ∀ i, K i}
    (hK : PField X K) (hk : P X k) (sk : Small X k)
    (hl : PC X l) (hn : PC X n) (ha : P X a) :
    PC X (fun i => Newton.solve (l i) (n i) (a i)) := by
  let state i j := Newton.rounds (l i) (n i) (a i) j
  let regs i j := ((state i j).y.val,(state i j).g.val)
  have hw := hK.bounded.list sk.succ
  obtain ⟨d,hd⟩ := hw.prod hw
  have ht : P X (fun i => regs i ((k i).log2 + 1)) := by
    refine hk.log2.succ.loop (A := fun i _ => List (K i) × List (K i))
      hk.small_log2.succ regs ?_ ?_ ?_
    · exact ⟨d,fun i j _ => hd i (⟨_,(state i j).y.small⟩,⟨_,(state i j).g.small⟩)⟩
    · have hc := hl.reg.read hK (P.const X 0)
      have hb := hK.inv (hK.add (hK.mul (two hK) ha) hc)
      exact ha.singleton.pair hb.singleton
    intro J Y σ h j _ _ hp
    have hy : PC Y (fun t => (state (σ t) (j t)).y) := hp.fst
    have hg : PC Y (fun t => (state (σ t) (j t)).g) := hp.snd
    have hf := hK.pull h
    have hs := hk.pull h
    have hu := (hl.pull h).reg
    have hv := (hn.pull h).reg
    have hz := hy.reg.sub hf (hg.reg.mul hf hs (((hy.reg.add hf hu).mul hf hs hy.reg).sub hf hv))
    have h₂ := PC.lit (fun t => k (σ t)) (two hf)
    have hb := hg.reg.mul hf hs (h₂.sub hf (hg.reg.mul hf hs ((hz.reg.add hf hz.reg).add hf hu)))
    exact hz.val.pair hb.val
  exact ht.fst

end ECSolve.Family.Bits
