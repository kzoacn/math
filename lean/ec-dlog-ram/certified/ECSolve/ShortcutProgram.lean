import ECSolve.Shortcut

/-!
# A binary program for the short scan

A single bounded loop maintains a point, a possibly known period, and a
possibly known first hit. Once the period has been found all remaining
iterations leave the registers unchanged. A separate branch invokes the
general program only when the order exceeded the scan bound.
-/

namespace ECSolve.Shortcut

open Primary TraceCRT.BinaryPT

abbrev State (G : Type*) := G × Option ℕ × Option ℕ

section Register

variable {G : Type*} [AddCommGroup G] [DecidableEq G] (P Q : G)

def init : State G := (P,none,if Q = 0 then some 0 else none)

def step (j : ℕ) (s : State G) : State G :=
  if s.2.1.isSome then s
  else if s.1 = 0 then (s.1,some (j+1),s.2.2)
  else (s.1+P,none,if s.1 = Q then first s.2.2 (some (j+1)) else s.2.2)

def state : ℕ → State G
  | 0 => init P Q
  | j+1 => step P Q j (state j)

def output (s : State G) : Option Answer := s.2.1.map fun r => (r,s.2.2)

def remaining (j n : ℕ) (s : State G) : Option Answer :=
  match s.2.1 with
  | some r => some (r,s.2.2)
  | none => walk P Q n s.1 (j+1) s.2.2

theorem remaining_step (j n : ℕ) (s : State G) :
    remaining P Q (j+1) n (step P Q j s) = remaining P Q j (n+1) s := by
  rcases s with ⟨A,(_|r),z⟩
  · by_cases h : A = 0 <;> simp [remaining,step,h,walk]
  rfl

theorem state_eq (j n : ℕ) :
    remaining P Q j n (state P Q j) =
      walk P Q (j+n) P 1 (if Q = 0 then some 0 else none) := by
  induction j generalizing n with
  | zero => rw [Nat.zero_add];rfl
  | succ j ih => rw [state,remaining_step,ih,show j+(n+1) = j+1+n by omega]

theorem output_eq (d : ℕ) :
    output (state P Q (Normalize.cutoff d)) = scan P Q d := by
  have hr (j : ℕ) (s : State G) : output s = remaining P Q j 0 s := by
    rcases s with ⟨A,(_|r),z⟩ <;> rfl
  rw [hr (Normalize.cutoff d),state_eq,Nat.add_zero,scan]

def Below (n : ℕ) (v : Option ℕ) : Prop := ∀ i, v = some i → i ≤ n

theorem Below.next {n : ℕ} {v : Option ℕ} (h : Below n v) : Below (n+1) v :=
  fun i e => (h i e).trans n.le_succ

theorem Below.first_next {n : ℕ} {v : Option ℕ} (h : Below n v) :
    Below (n+1) (first v (some (n+1))) := by
  cases v with
  | none => simp [Below,first]
  | some _ => exact h.next

theorem state_bound (j : ℕ) : Below j (state P Q j).2.1 ∧ Below j (state P Q j).2.2 := by
  induction j with
  | zero =>
    by_cases h : Q = 0 <;> simp [state,init,h,Below]
  | succ j ih =>
    rw [state,step]
    split
    · exact ⟨ih.1.next,ih.2.next⟩
    split
    · exact ⟨by simp [Below],ih.2.next⟩
    refine ⟨by simp [Below],?_⟩
    dsimp only
    split
    · exact ih.2.first_next
    exact ih.2.next

theorem Below.width {j n : ℕ} {v : Option ℕ} (h : Below j v) (hj : j ≤ n) :
    (encode v).width ≤ (encode n).width + 2 := by
  cases v with
  | none => rw [width_encode_none];omega
  | some i =>
    rw [width_encode_some,width_encode_nat,width_encode_nat]
    have := Nat.size_le_size ((h i rfl).trans hj)
    omega

end Register

section Uniform

variable {I : Type} {X : I → Tree}
  {G : I → Type} [∀ i, AddCommGroup (G i)] [∀ i, DecidableEq (G i)] [∀ i, Pack (G i)]
  {A B : ∀ i, G i} {s : ∀ i, State (G i)} {n j d : I → ℕ}

theorem step_program (h : GroupProgram X G) (hA : P X A) (hB : P X B)
    (hj : P X j) (hs : P X s) :
    P X (fun i => step (A i) (B i) (j i) (s i)) := by
  have hf : P X (fun i => first (s i).2.2 (some (j i+1))) := by
    apply (hs.snd.snd.isSome.bite hs.snd.snd hj.succ.some).congr
    intro i
    cases (s i).2.2 <;> rfl
  have hz := (h.eq hs.fst hB).ite hf hs.snd.snd
  have hstop := hs.fst.pair (hj.succ.some.pair hs.snd.snd)
  have hmove := (h.addFn (.self X) hs.fst hA).pair ((P.const X (none : Option ℕ)).pair hz)
  exact hs.snd.fst.isSome.bite hs ((h.eq hs.fst h.zero).ite hstop hmove)

theorem state_program (h : GroupProgram X G) (hA : P X A) (hB : P X B)
    (hn : P X n) (hs : Small X n) :
    P X (fun i => state (A i) (B i) (n i)) := by
  refine hn.loop hs (fun i j => state (A i) (B i) j) ?_ ?_ ?_
  · obtain ⟨e,he⟩ := h.bounded
    have hv := hn.width.add (Small.const X 2)
    obtain ⟨c,hc⟩ := (((Small.width X).cap e).add (hv.add hv).succ).succ
    refine ⟨c,fun i j hj => le_trans ?_ (hc i)⟩
    have hh := state_bound (A i) (B i) j
    exact Nat.succ_le_succ (Nat.add_le_add (he i _) (Nat.succ_le_succ
      (Nat.add_le_add (hh.1.width hj) (hh.2.width hj))))
  · exact hA.pair ((P.const X (none : Option ℕ)).pair
      ((h.eq hB h.zero).ite (P.const X (some 0)) (P.const X (none : Option ℕ))))
  intro J Y σ sub j _ hj hu
  exact step_program (h.pull sub) (hA.pull sub) (hB.pull sub) hj hu

theorem scan_program (h : GroupProgram X G) (hA : P X A) (hB : P X B)
    (hd : P X d) (hs : Small X d) : P X (fun i => scan (A i) (B i) (d i)) := by
  have hu := state_program h hA hB (Normalize.Bits.cutoff_program hd)
    (Normalize.Bits.cutoff_small hs)
  have ho : P X (fun i => output (state (A i) (B i) (Normalize.cutoff (d i)))) := by
    apply hu.snd.fst.optionMap
    intro J Y σ sub r hr
    exact hr.pair (hu.snd.snd.pull sub)
  exact ho.congr fun _ => output_eq ..

end Uniform

theorem attempt_program : P CurveInput.word attempt := by
  have hD := InputBits.input
  have hF := InputBits.field (InputBits.presentation hD)
  have hg := Program.group hF (InputBits.curve hD)
  exact scan_program hg (InputBits.base hD) (InputBits.target hD)
    (Algorithm.q_program.size.npow_const 2) (Algorithm.q_program.bitSize.pow 2)

theorem runWith_program {fallback : CurveInput → Answer}
    (h : P scaledWord fallback) : P scaledWord (runWith fallback) := by
  apply (attempt_program.scaled CurveInput.q).optionCases
  · intro J Y σ s he
    exact (h.pull s).congr fun j => by rw [runWith,he j]
  intro J Y σ s z he hz
  exact hz.congr fun j => by rw [runWith,he j]

theorem run_program (h : P scaledWord Algorithm.run) : P scaledWord run :=
  runWith_program h

theorem result_program (h : P scaledWord Algorithm.run) : P scaledWord result :=
  (run_program h).snd

#print axioms run_eq
#print axioms run_program

end ECSolve.Shortcut
