import ECSolve.AlgorithmBits
import ECSolve.PrimaryExamples

/-!
# A one-pass short-order branch

Walk through P, 2P, ... until the first return to the identity, keeping
the earliest hit, including a possible hit at index zero. A completed
walk returns the exact period even in the absence of a logarithm. The
general algorithm is called only after the bounded walk has failed.
-/

namespace ECSolve.Shortcut

open Primary TraceCRT.BinaryPT

def first (saved next : Option ℕ) : Option ℕ :=
  match saved with
  | some i => some i
  | none => next

section Walk

variable {G : Type*} [AddCommGroup G] [DecidableEq G] (P Q : G)

/-- Tail recursion uses a current point, an index and one optional index. -/
def walk : ℕ → G → ℕ → Option ℕ → Option Answer
  | 0,_,_,_ => none
  | n+1,A,j,s =>
    if A = 0 then some (j,s)
    else walk n (A+P) (j+1) (if A = Q then first s (some j) else s)

theorem walk_eq (n : ℕ) (A : G) (j : ℕ) (s : Option ℕ) :
    walk P Q n A j s = (Normalize.trial P 0 n A).map fun r =>
      (j+r,first s ((Normalize.trial P Q r A).map (j+·))) := by
  induction n generalizing A j s with
  | zero => rfl
  | succ n ih =>
    rw [walk,Normalize.trial]
    by_cases he : A = 0
    · rw [if_pos he,if_pos he,Option.map_some,Normalize.trial]
      cases s <;> rfl
    rw [if_neg he,if_neg he,ih]
    cases h : Normalize.trial P 0 n (A+P) with
    | none => rfl
    | some r =>
      simp only [Option.map_some,Normalize.trial]
      rw [show j+1+r = j+(r+1) by omega]
      by_cases hh : A = Q
      · rw [if_pos hh,if_pos hh,Option.map_some]
        cases s <;> rfl
      rw [if_neg hh,if_neg hh]
      cases h' : Normalize.trial P Q r (A+P) with
      | none => rfl
      | some k =>
        simp only [Option.map_some]
        rw [show j+1+k = j+(k+1) by omega]

def scan (d : ℕ) : Option Answer :=
  walk P Q (Normalize.cutoff d) P 1 (if Q = 0 then some 0 else none)

theorem scan_eq (d : ℕ) :
    scan P Q d = (Normalize.shortOrder P d).map fun r => (r,Normalize.trial P Q r 0) := by
  rw [scan,walk_eq,Normalize.shortOrder]
  cases he : Normalize.trial P 0 (Normalize.cutoff d) P with
  | none => rfl
  | some r =>
    simp only [Option.map_some,Normalize.trial,zero_add]
    by_cases hq : Q = 0
    · rw [if_pos hq,if_pos hq.symm,Nat.add_comm 1]
      rfl
    rw [if_neg hq,if_neg (Ne.symm hq),Nat.add_comm 1]
    cases h : Normalize.trial P Q r P with
    | none => rfl
    | some k =>
      simp only [Option.map_some,first]
      rw [Nat.add_comm 1]

theorem scan_correct {d : ℕ} {z : Answer} (h : scan P Q d = some z) : Correct P Q z := by
  rw [scan_eq] at h
  cases he : Normalize.shortOrder P d with
  | none => rw [he] at h; contradiction
  | some r =>
    rw [he,Option.map_some] at h
    obtain rfl := Option.some.inj h
    exact ⟨(Normalize.shortOrder_some he).1,Normalize.trial_valid he Q⟩

end Walk

def limit (D : CurveInput) : ℕ := D.q.size ^ 2

def attempt (D : CurveInput) : Option Answer := scan D.P D.Q (limit D)

def runWith (fallback : CurveInput → Answer) (D : CurveInput) : Answer :=
  match attempt D with
  | some z => z
  | none => fallback D

def run : CurveInput → Answer := runWith Algorithm.run

def result (D : CurveInput) : Option ℕ := (run D).2

theorem attempt_none (D : CurveInput) :
    attempt D = none ↔ Normalize.cutoff (limit D) < addOrderOf D.P := by
  rw [attempt,scan_eq,Option.map_eq_none_iff]
  constructor
  · intro h
    obtain ⟨hn,_,hk⟩ := Count.annihilator_spec D
    exact (Normalize.shortOrder_none h).order hn (hk D.P)
  intro h
  cases he : Normalize.shortOrder D.P (limit D) with
  | none => rfl
  | some r =>
    obtain ⟨ho,_,hb⟩ := Normalize.shortOrder_some he
    exact (h.not_ge (ho ▸ hb)).elim

theorem short_independent (u v : CurveInput → Answer) (D : CurveInput)
    (h : addOrderOf D.P ≤ Normalize.cutoff (limit D)) : runWith u D = runWith v D := by
  have hn := mt (attempt_none D).mp h.not_gt
  unfold runWith
  cases he : attempt D with
  | none => exact (hn he).elim
  | some _ => rfl

theorem run_eq (D : CurveInput) : run D = Algorithm.run D := by
  rw [run,runWith]
  cases h : attempt D with
  | none => rfl
  | some z =>
    have hv := scan_correct D.P D.Q h
    rw [Algorithm.run_eq]
    exact hv.unique (reference_correct D)

theorem period (D : CurveInput) : (run D).1 = addOrderOf D.P := by
  rw [run_eq,Algorithm.period]

theorem result_eq (D : CurveInput) : result D = Algorithm.result D :=
  congrArg Prod.snd (run_eq D)

theorem correct (D : CurveInput) :
    (result D = none ↔ ¬ ∃ j : ℕ, j • D.P = D.Q) ∧
    ∀ j : ℕ, result D = some j ↔ j • D.P = D.Q ∧ ∀ i : ℕ, i • D.P = D.Q → j ≤ i := by
  rw [result_eq]
  exact Algorithm.correct D

end ECSolve.Shortcut
