import ECSolve.HKZMachine

/-!
# Accumulating transition charges and compiling bounded walks

One edge of the stack controller can include a search with many visited
nodes. A complete reduction takes strictly fewer than twice its reported
charge in stack transitions. The proof uses this inequality to reserve a
uniform loop bound, then pads a finished run with zero-charge idle moves.
-/

namespace ECSolve.HKZ.Machine

open ECSolve.TraceCRT.BinaryPT

variable {N W W' c a b t m : ℕ} {x y z u : Tree}

/-- A stack walk with width at most W, total reported charge c and t edges. -/
inductive Walk (N W : ℕ) : Tree → Tree → ℕ → ℕ → Prop
  | nil (x : Tree) (hx : x.width ≤ W) : Walk N W x x 0 0
  | cons {x y z : Tree} {a b t : ℕ} (hx : x.width ≤ W) (he : Edge N x y a)
      (rest : Walk N W y z b t) : Walk N W x z (a+b) (t+1)

theorem Walk.mono (hp : Walk N W x y c t) (hw : W ≤ W') : Walk N W' x y c t := by
  induction hp with
  | nil x h => exact .nil _ (h.trans hw)
  | cons h e _ ih => exact .cons (h.trans hw) e ih

theorem Walk.start_width (hp : Walk N W x y c t) : x.width ≤ W := by
  cases hp with
  | nil _ h => exact h
  | cons h _ _ => exact h

theorem Walk.end_width (hp : Walk N W x y c t) : y.width ≤ W := by
  induction hp with
  | nil _ h => exact h
  | cons _ _ _ ih => exact ih

theorem Walk.append (hp : Walk N W x y a t) (hq : Walk N W y z b m) :
    Walk N W x z (a+b) (t+m) := by
  induction hp with
  | nil => simpa only [Nat.zero_add] using hq
  | cons hx e _ ih =>
    rw [Nat.add_assoc, Nat.succ_add]
    exact .cons hx e (ih hq)

def CallRun (N W : ℕ) (x y : Tree) (c : ℕ) : Prop :=
  ∃ t, Walk N W x y c t ∧ t < 2*c

def ResumeRun (N W : ℕ) (x y : Tree) (c : ℕ) : Prop :=
  ∃ t, Walk N W x y c t ∧ t ≤ 2*c

theorem CallRun.mono (hp : CallRun N W x y c) (hw : W ≤ W') :
    CallRun N W' x y c := by
  obtain ⟨t, ht, hm⟩ := hp
  exact ⟨t, ht.mono hw, hm⟩

theorem CallRun.leaf (hx : x.width ≤ W) (hy : y.width ≤ W) (he : Edge N x y 1) :
    CallRun N W x y 1 :=
  ⟨1, .cons hx he (.nil y hy), by decide⟩

theorem ResumeRun.start (hp : ResumeRun N W y z b) (hx : x.width ≤ W)
    (he : Edge N x y 1) : CallRun N W x z (1+b) := by
  obtain ⟨m, hm, hl⟩ := hp
  exact ⟨m+1, .cons hx he hm, by omega⟩

theorem CallRun.resume (hp : CallRun N W x y a) (he : Edge N y z c)
    (hq : ResumeRun N W z u b) : ResumeRun N W x u (a+(c+b)) := by
  obtain ⟨t, ht, ha⟩ := hp
  obtain ⟨m, hm, hb⟩ := hq
  exact ⟨t+(m+1), ht.append (.cons ht.end_width he hm), by omega⟩

theorem CallRun.finish (hp : CallRun N W x y a) (he : Edge N y z c)
    (hz : z.width ≤ W) : ResumeRun N W x z (a+c) := by
  simpa only [add_zero] using hp.resume he (show ResumeRun N W z z 0 from
    ⟨0, .nil z hz, by decide⟩)

/-- A trajectory records exactly the visited stack and current counter.
The numerical transition charge can be recovered by one step program. -/
theorem Walk.trajectory (hp : Walk N W x y c t) :
    ∃ s : ℕ → Tree × ℕ,
      s 0 = (x,0) ∧ (∀ j, t ≤ j → s j = (y,c)) ∧
      (∀ j, (s j).1.width ≤ W ∧ (s j).2 ≤ c) ∧
      ∀ j, j < t → ∃ q, Edge N (s j).1 (s (j+1)).1 q ∧ (s (j+1)).2 = (s j).2 + q := by
  induction hp with
  | nil x hx =>
    exact ⟨fun _ => (x,0), rfl, fun _ _ => rfl, fun _ => ⟨hx,le_rfl⟩,
      fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | @cons x y z a b m hx he _ ih =>
    obtain ⟨s, hs, hf, hw, ht⟩ := ih
    let u : ℕ → Tree × ℕ
      | 0 => (x,0)
      | j+1 => ((s j).1, a+(s j).2)
    refine ⟨u, rfl, ?_, ?_, ?_⟩
    · rintro (_|j) hj
      · omega
      · simp only [u, hf j (by omega)]
    · rintro (_|j)
      · exact ⟨hx, Nat.zero_le _⟩
      · exact ⟨(hw j).1, Nat.add_le_add_left (hw j).2 _⟩
    · rintro (_|j) hj
      · exact ⟨a, by simpa only [u, hs] using he, by simp [u, hs]⟩
      · obtain ⟨q, hq, hcost⟩ := ht j (by omega)
        exact ⟨q, hq, by simp only [u, hcost, Nat.add_assoc]⟩

/-- A single program for the next stack and the increment, on all
admissible states of the family. -/
def StepProgram : Prop :=
  ∀ {I : Type} {X : I → Tree} {r : I → ℕ} {x y : I → Tree} {c : I → ℕ},
    Small X (fun i => (r i+2)^(r i+1)) → P X x →
      (∀ i, Edge (r i) (x i) (y i) (c i)) → P X (fun i => (y i,c i))

theorem walk_program (hs : StepProgram) {I : Type} {X : I → Tree}
    {r w c t : I → ℕ} {x y : I → Tree}
    (hr : Small X (fun i => (r i+2)^(r i+1))) (hw : Small X w)
    (ht : P X t) (hts : Small X t) (hx : P X x)
    (hp : ∀ i, ∃ m, Walk (r i) (w i) (x i) (y i) (c i) m ∧ m ≤ t i ∧ c i ≤ t i)
    (hf : ∀ i, Edge (r i) (y i) (y i) 0) :
    P X (fun i => (y i,c i)) := by
  choose m hm hmt hct using hp
  choose s h0 he hb hstep using fun i => (hm i).trajectory
  obtain ⟨k, hk⟩ := (hw.add hts.size.succ).succ
  have hwidth (i : I) (j : ℕ) (_hj : j ≤ t i) : (encode (s i j)).width ≤ ((X i).width+2)^k := by
    rw [width_encode_prod, encode_tree, width_encode_nat]
    exact (Nat.succ_le_succ (Nat.add_le_add (hb i j).1
      (Nat.succ_le_succ (Nat.size_le_size ((hb i j).2.trans (hct i)))))).trans (hk i)
  have hnext (i : I) (j : ℕ) :
      ∃ q, Edge (r i) (s i j).1 (s i (j+1)).1 q ∧ (s i (j+1)).2 = (s i j).2 + q := by
    by_cases h : j < m i
    · exact hstep i j h
    · rw [he i j (by omega), he i (j+1) (by omega)]
      exact ⟨0, hf i, rfl⟩
  refine (ht.loop (A := fun _ _ => Tree × ℕ) hts s ⟨k,hwidth⟩
    ((hx.pair (P.const X 0)).congr fun i => (h0 i).symm) ?_).congr
      (fun i => he i _ (hmt i))
  intro J Y σ hσ j _ _ hu
  choose q hq hc using fun v => hnext (σ v) (j v)
  have hmove := hs (hr.pull hσ) hu.fst hq
  exact (hmove.fst.pair (hu.snd.nadd hmove.snd)).congr fun v =>
    Prod.ext rfl (hc v).symm

end ECSolve.HKZ.Machine
