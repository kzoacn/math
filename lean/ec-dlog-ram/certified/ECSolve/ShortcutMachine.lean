import ECSolve.ShortcutProgram

/-!
# Testing for short order on the original binary word

The initial machine emits a flag with either a complete answer or the
untouched input. A constant number of stack edits strips the flag. Only
the failure branch starts the general machine, including its internal
padding stage. The short-case polynomial bound and the general bound
apply to the same finite controller.
-/

namespace ECSolve.Shortcut

open Primary TraceCRT.BinaryPT StackVM StackVM.Machine

def stage (D : CurveInput) : Tree :=
  match attempt D with
  | some z => .pair (.num 1) (encode z)
  | none => .pair (.num 0) D.word

theorem stage_program : P CurveInput.word stage := by
  apply attempt_program.optionCases
  · intro J Y σ s he
    exact ((P.const Y (Tree.num 0)).treePair s.data).congr fun j => by rw [stage,he j]
  intro J Y σ s z he hz
  exact ((P.const Y (Tree.num 1)).treePair hz.raw).congr fun j => by rw [stage,he j]

private def flag (v : View) : Bool := v.main.1.getD false

private def dispatch (fallback : Machine) : Machine :=
  let pop := Expand.dropDigit
  pop.seq (branch flag (pop.seq pop) (pop.seq fallback))

private theorem drop_runs (b c : Bool) (w a : Word) :
    Expand.dropDigit.Runs (io (b::c::w) a) (io w a) 1 :=
  atom_runs _ _

private theorem success (M : Machine) (v : Tree) (s a : Word) :
    (dispatch M).Runs (io ((Tree.pair (.num 1) v).bits ++ s) a) (io (v.bits ++ s) a) 4 :=
  (drop_runs false true (true::true::false::false::v.bits ++ s) a).seq
    (.yes (g := flag) rfl ((drop_runs true true (false::false::v.bits ++ s) a).seq
      (drop_runs false false (v.bits ++ s) a)))

private theorem failure (M : Machine) (x : Tree) (s a : Word) {out : Store} {t : ℕ}
    (h : M.Runs (io (x.bits ++ s) a) out t) :
    (dispatch M).Runs (io ((Tree.pair (.num 0) x).bits ++ s) a) out (t+3) := by
  rw [show t+3 = 1 + (1+t+1) by omega]
  exact (drop_runs false true (false::false::x.bits ++ s) a).seq
    (.no (g := flag) rfl ((drop_runs false false (x.bits ++ s) a).seq h))

/-- Short success avoids the fallback completely. In particular no
padding or torsion-denominator computation precedes the scan. -/
theorem front_machine {fallback : CurveInput → Answer} (h : P scaledWord fallback) :
    ∃ M : Machine, ∃ d a k : ℕ, ∀ (D : CurveInput) (s u : Word),
      M.Runs (io (D.word.bits ++ s) u) (io ((encode (runWith fallback D)).bits ++ s) u)
        ((D.word.width + 2)^d + 4 +
          if addOrderOf D.P ≤ Normalize.cutoff (limit D) then 0
          else runCost D.word.width (scaleBudget D.q) a k) := by
  obtain ⟨L,d,hL⟩ := stage_program.bitMachine
  obtain ⟨R,a,k,hR⟩ := h.scaled_machine Algorithm.q_program
  refine ⟨L.seq (dispatch R),d,a,k,fun D s u => ?_⟩
  have hs := hL D s u
  rw [encode_tree,stage] at hs
  rw [runWith]
  cases he : attempt D with
  | none =>
    have hh := (attempt_none D).mp he
    rw [he] at hs
    rw [if_neg hh.not_ge]
    exact (hs.seq (failure R D.word s u (hR D s u))).mono (by omega)
  | some z =>
    have hh : addOrderOf D.P ≤ Normalize.cutoff (limit D) :=
      le_of_not_gt (fun ht => by rw [(attempt_none D).mpr ht] at he;contradiction)
    rw [he] at hs
    rw [if_pos hh,Nat.add_zero]
    exact hs.seq (success R (encode z) s u)

private theorem full_bound (d a k : ℕ) :
    ∃ c : ℕ, ∀ D : CurveInput,
      (D.word.width+2)^d + 4 + runCost D.word.width (scaleBudget D.q) a k ≤ time D.q c := by
  have hw := (Small.width CurveInput.word).scaled CurveInput.q
  have hp := Small.scaleBudget CurveInput.word CurveInput.q
  have hcost := ((hw.cap a).add ((Small.const scaledWord 12).mul hp)).add
    (((hw.add hp).add (Small.const scaledWord 5)).pow k)
  obtain ⟨e,he⟩ := ((hw.cap d).add (Small.const scaledWord 4)).add hcost
  refine ⟨8*e,fun D => (he D).trans ?_⟩
  unfold scaled
  rw [width_padded]
  exact time_bound D e

/-- The order occurs only in this time estimate. The input is the
ordinary curve word and no extra hint is supplied to the machine. -/
theorem machine (h : P scaledWord Algorithm.run) :
    ∃ M : Machine, ∃ b c : ℕ, ∀ (D : CurveInput) (s u : Word),
      M.Runs (io (D.word.bits ++ s) u) (io ((encode (run D)).bits ++ s) u)
        (if addOrderOf D.P ≤ Normalize.cutoff (limit D) then (D.q.size+3)^b
          else time D.q c) := by
  obtain ⟨M,d,a,k,hm⟩ := front_machine h
  obtain ⟨b,hb⟩ := (Algorithm.encoded_width.cap d).add (Small.const _ 4)
  obtain ⟨c,hc⟩ := full_bound d a k
  refine ⟨M,b,c,fun D s u => (hm D s u).mono ?_⟩
  split
  · rw [Nat.add_zero]
    exact hb D
  exact hc D

theorem steps (h : P scaledWord Algorithm.run) :
    ∃ M : Machine, ∃ b c : ℕ, ∀ D : CurveInput,
      M.step^[if addOrderOf D.P ≤ Normalize.cutoff (limit D) then (D.q.size+3)^b
          else time D.q c] (some M.start, io D.word.bits []) =
        (none,io (encode (run D)).bits []) := by
  obtain ⟨M,b,c,hm⟩ := machine h
  exact ⟨M,b,c,fun D => by simpa only [List.append_nil] using (hm D [] []).iterate⟩

#print axioms machine
#print axioms steps

end ECSolve.Shortcut
