import ECSolve.TunedBudget

/-!
# The implementation and time tradeoff use the same internal machine

The exponent of the main computation is chosen before the policy.
The first part of the computation reads the original encoding and writes
a compact description of the auxiliary word. The expansion is linear in
the length written, and both stages are charged in full.
-/

namespace ECSolve.Tuned
open Primary TraceCRT.BinaryPT StackVM Turing ECIdentity.Rate

variable {A : Type} [Pack A] {v : CurveInput → A}

/-- A single finite stack controller for all valid choices of B and d. -/
def Main (M : Machine) (v : CurveInput → A) (k : ℕ) : Prop :=
  ∀ (i : Job) (s u : Word), M.Runs (io ((Job.word i).bits ++ s) u)
    (io ((encode (v i.D)).bits ++ s) u) (((Job.word i).width + 2)^k)

theorem compile (h : P Job.word (fun i => v i.D)) :
    ∃ M : Machine, ∃ k : ℕ, 0 < k ∧ Main M v k := by
  obtain ⟨M,k,hM⟩ := h.bitMachine
  exact ⟨M,k+1,Nat.succ_pos _,fun i s u =>
    (hM i s u).mono (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))⟩

theorem output_program {E : Engine} (impl : Implements E) :
    P Job.word (fun i => Algorithm.run i.D) :=
  (Job.program impl).congr (Job.run_eq impl)

theorem result_program {E : Engine} (impl : Implements E) :
    P Job.word (fun i => Algorithm.result i.D) :=
  (output_program impl).snd

variable {M : Machine} {d : ℕ → ℕ} {t : ℝ} {k : ℕ}

def front (N M : Machine) := (N.seq Expand.expand).seq M

theorem Main.prepare (h : Main M v k) (p : Policy d) :
    ∃ N : Machine, ∃ a : ℕ, ∀ (D : CurveInput) (s u : Word),
      (front N M).Runs (io (D.word.bits ++ s) u) (io ((encode (v D)).bits ++ s) u)
        (steps d a k (bitSpan D.q)) := by
  obtain ⟨N,a,hN⟩ := p.start.bitMachine
  refine ⟨N,a,fun D s u => ?_⟩
  let i := p.job D
  have h₀ := hN D s u
  rw [encode_tree] at h₀
  have h₁ := Expand.expand_runs i.code i.budget.size s u
  have h₂ := h i s u
  have h₃ := (h₀.seq h₁).seq h₂
  apply h₃.mono
  unfold steps
  refine Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left i.start_le _) ?_)
    (Nat.pow_le_pow_left i.word_le _)
  change 12 * i.span ≤ 24*i.budget
  have := i.span_le
  omega

/-- Time bounds for the very same input and output encodings on the two
machine models. These clocks bound the runtime from above. -/
def Timed (v : CurveInput → A) (c : ℝ) : Prop :=
  (∃ s : ℕ, ∃ δ : MultiTape.Control (Fin (s+1)), ∃ time : ℕ → ℕ,
    Specification.rate time c ∧
    ∀ D : CurveInput, MultiTape.Within δ (Specification.input D) (encode (v D)).bits (time D.q)) ∧
  (∃ a s : ℕ, ∃ N : TM0.Machine (Fin (a+3)) (Fin (s+1)), ∃ time : ℕ → ℕ,
    Specification.rate time (2*c) ∧
    ∀ D : CurveInput, Specification.halts N (Specification.input D) (encode (v D)).bits (time D.q))

theorem Main.timed (h : Main M v k) (hk : 0 < k) (p : Policy d) (ht : Tuning d t) :
    Timed v (k * factor t) := by
  obtain ⟨N,a,hN⟩ := h.prepare p
  have hrun (D : CurveInput) : (front N M).Runs (io (D.word.bits) [])
      (io ((encode (v D)).bits) []) (steps d a k (bitSpan D.q)) := by
    simpa only [List.append_nil] using hN D [] []
  constructor
  · obtain ⟨s,δ,hδ⟩ := MultiTape.simulate (front N M)
    have hr := multi_rate a ht hk
    refine ⟨s,δ,fun q => multiSteps d a k (bitSpan q),⟨hr.field,fun _ hε => hr.upper hε⟩,
      fun D => ?_⟩
    rw [Specification.input_eq]
    exact hδ (hrun D)
  · obtain ⟨b,s,L,hL⟩ := single_tape (front N M)
    have hr := single_rate a ht hk
    refine ⟨b,s,L,fun q => singleSteps d a k (bitSpan q),⟨hr.field,fun _ hε => hr.upper hε⟩,
      fun D => ?_⟩
    rw [Specification.input_eq]
    apply (hL (hrun D)).mono
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add
      (D.bits_le.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (size_le_bitSpan _))
        le_rfl)) le_rfl) le_rfl)

theorem Timed.logarithm {c : ℝ} (h : Timed Algorithm.result c) :
    Specification.SearchAt (2*c) := by
  obtain ⟨a,s,L,time,hr,hL⟩ := h.2
  refine ⟨a,s,L,time,hr,fun D => ⟨_,Algorithm.correct D,?_⟩⟩
  rw [Specification.output_eq]
  exact hL D

theorem Timed.both {c : ℝ} (h : Timed Algorithm.run c) :
    Specification.OrderAndSearchAt (2*c) := by
  obtain ⟨a,s,L,time,hr,hL⟩ := h.2
  refine ⟨a,s,L,time,hr,fun D => ⟨_,_,Algorithm.pair_correct D,?_⟩⟩
  rw [Specification.pair_output_eq]
  exact hL D

end ECSolve.Tuned
