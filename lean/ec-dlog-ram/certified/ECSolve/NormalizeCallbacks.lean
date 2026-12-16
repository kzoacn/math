import ECSolve.NormalizeLoops
import ECSolve.NormalizeSetup
import ECSolve.NormalizeAll

/-!
# Binary implementation of the prefix interface

The order evaluator is used only at lengths at most m+1. The marked
evaluator is used only at lengths at most m. The composition rule
allows other parts of a program to reindex an input family and carry
additional data.
-/

namespace ECSolve.Normalize.Bits
open ECSolve.TraceCRT.BinaryPT ECIdentity.Search Driver

instance : Pack Result :=
  ⟨fun z => encode (z.period,z.answer,z.requests)⟩

variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Pack (K i)]
    {m : I → ℕ} {f : ∀ i, Prefixes (K i)}

/-- A program on queries in a specified range, uniform in the index. -/
def PrefixProgram (X : I → Tree) (m : I → ℕ) (g : ∀ i, ℕ → K i) : Prop :=
  ∀ {J : Type} {Y : J → Tree} {σ : J → I}, TraceCRT.BinaryPT.Sub X Y σ →
    ∀ {n : J → ℕ}, (∀ j, n j ≤ m (σ j)) → P Y n → P Y (fun j => g (σ j) (n j))

structure PrefixPrograms (X : I → Tree) (m : I → ℕ) (f : ∀ i, Prefixes (K i)) : Prop where
  base : PrefixProgram X (fun i => m i+1) (fun i => (f i).base)
  mark : PrefixProgram X m (fun i => (f i).mark)

variable [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]

theorem PrefixPrograms.order (h : PrefixPrograms X m f) (hf : PField X K) (hm : P X m) :
    PF X (fun i => Replay.orderFn (m i) (f i)) := by
  intro J Y σ s n hn
  have hz := h.base s (n := fun _ => 1) (fun _ => Nat.succ_le_succ (Nat.zero_le _)) (P.const Y 1)
  have hv := h.base s (n := fun j => min (n j) (m (σ j)) + 1)
    (fun _ => Nat.succ_le_succ (min_le_right ..)) (hn.nmin (hm.pull s)).succ
  have k := hf.pull s
  exact (k.isZero (k.sub hv hz)).bnot.congr fun _ => by simp [Replay.orderFn,orderTest,ne_eq]

theorem PrefixPrograms.marked (h : PrefixPrograms X m f) (hf : PField X K) (hm : P X m) :
    PF X (fun i => Replay.markFn (m i) (f i)) := by
  intro J Y σ s n hn
  have hv := h.mark s (n := fun j => min (n j) (m (σ j)))
    (fun _ => min_le_right ..) (hn.nmin (hm.pull s))
  exact ((hf.pull s).isZero hv).bnot.congr fun _ => by simp [Replay.markFn,markTest,ne_eq]

theorem PrefixPrograms.run {G : I → Type} [∀ i, AddGroup (G i)] {p q : ∀ i, G i}
    {w₀ w : ∀ i, ℕ → K i} (h : PrefixPrograms X m f) (hf : PField X K) (hm : P X m)
    (correct : ∀ i, Correct (f i) (m i) (w₀ i) (w i))
    (exec : ∀ i, Executed (p i) (q i) (m i) (w₀ i) (w i) ((f i).run (m i))) :
    P X (fun i => (f i).run (m i)) := by
  have hr := replay_program (order := fun i => Replay.orderFn (m i) (f i))
    (mark := fun i => Replay.markFn (m i) (f i)) hm
    (fun {_ _ _} s {_} hn => h.order hf hm s hn)
    (fun {_ _ _} s {_} hn => h.marked hf hm s hn)
  exact (hr.pair (calls hr)).congr fun i => Replay.driver (correct i) (exec i)

variable {u : I → Mode} {z : I → Transcript × List Request} {r : I → Result}

omit [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] in
theorem delivery (hu : P X u) (hz : P X z) :
    P X (fun i => deliver (u i) (z i)) := by
  have ht := (transcript hz.fst).snd.snd
  exact ht.fst.pair ((selected_answer hu ht.fst ht.snd.snd).pair hz.snd)

omit [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] in
theorem result_fields (h : P X r) :
    P X (fun i => ((r i).period,(r i).answer,(r i).requests)) := h

end ECSolve.Normalize.Bits
