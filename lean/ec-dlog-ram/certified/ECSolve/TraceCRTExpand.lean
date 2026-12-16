import ECSolve.TraceCRTScale

/-!
# Linear-time expansion of a power-of-two budget

An ordinary polynomial-time prelude writes 2^h next to the original input.
One pass over its h low zero bits doubles a unary stack once per bit.
The total size of all doublings is geometric. The resulting unary stack
writes the low bits of 2^(2^h) without charging a polynomial compiler
overhead to the full-length padding.
-/

namespace ECSolve.TraceCRT.BinaryPT

open StackVM StackVM.Machine

namespace Expand

/-- Insert n tokens for low zero bits of a number. -/
def tokens : ℕ → Word → Word
  | 0, s => s
  | n+1, s => true :: false :: tokens n s

def last (s : Word) := true :: true :: false :: false :: s

theorem tokens_eq (n : ℕ) (s : Word) :
    (Tree.num (2 ^ n)).bits ++ s = tokens n (last s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hpow : 2 ^ (n+1) = Nat.bit false (2 ^ n) := by
      rw [pow_succ', Nat.bit_val, Bool.toNat_false, Nat.add_zero]
    rw [hpow]
    change Tree.digits (Nat.bit false (2 ^ n)).bits ++ s = _
    rw [Nat.bits_append_bit _ _ (fun h => ((Nat.pow_pos (by decide : 0 < 2)).ne' h).elim)]
    exact congrArg (fun xs => true :: false :: xs) ih

/-- The two numbers in this invariant describe unary scratch stacks.
Neither number is accessible to the transition function. -/
def state (s a : Word) (n k : ℕ) : Store :=
  ⟨s, a, List.replicate n true, List.replicate k true, fun _ => []⟩

def initial : Machine := atom fun _ => { idle with main := .pop₂, buffer := .push true }

def dropDigit : Machine := atom fun _ => { idle with main := .pop₂ }

def fromBuf (v : View) : Bool := v.buffer.1.isSome
def fromMarks (v : View) : Bool := v.marks.1.isSome
def lowBit (v : View) : Bool := v.main.2 == some false

def duplicateMarks : Machine :=
  loop fromBuf (atom fun _ => { idle with buffer := .pop, marks := .push₂ true true })

def returnMarks : Machine :=
  loop fromMarks (atom fun _ => { idle with marks := .pop, buffer := .push true })

def doubleStack : Machine := (dropDigit.seq duplicateMarks).seq returnMarks
def grow : Machine := loop lowBit doubleStack

def writeDigits : Machine :=
  loop fromBuf (atom fun _ => { idle with buffer := .pop, main := .push₂ true false })

def finish : Machine := atom fun _ => { idle with main := .push₂ false true }

def expand : Machine := ((initial.seq grow).seq writeDigits).seq finish

theorem duplicate_runs (s a : Word) (n k : ℕ) :
    duplicateMarks.Runs (state s a n k) (state s a 0 (k + 2*n)) (2*n + 1) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero]
    exact loop_stop (g := fromBuf) rfl _
  | succ n ih =>
    have h : (atom (fun _ => { idle with buffer := .pop, marks := .push₂ true true })).Runs
        (state s a (n+1) k) (state s a n (k+2)) 1 := by
      simp only [state, List.replicate_succ]
      exact atom_runs _ _
    have hr := Runs.loop_go (g := fromBuf) rfl h (ih (k+2))
    rw [show k + 2 * (n + 1) = k + 2 + 2*n by omega]
    exact hr.mono (by omega)

theorem return_runs (s a : Word) (n k : ℕ) :
    returnMarks.Runs (state s a k n) (state s a (k+n) 0) (2*n + 1) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero]
    exact loop_stop (g := fromMarks) rfl _
  | succ n ih =>
    have h : (atom (fun _ => { idle with marks := .pop, buffer := .push true })).Runs
        (state s a k (n+1)) (state s a (k+1) n) 1 := by
      simp only [state, List.replicate_succ]
      exact atom_runs _ _
    have hr := Runs.loop_go (g := fromMarks) rfl h (ih (k+1))
    rw [show k + (n+1) = k+1+n by omega]
    exact hr.mono (by omega)

theorem double_runs (s a : Word) (n : ℕ) :
    doubleStack.Runs (state (true :: false :: s) a n 0) (state s a (2*n) 0) (6*n + 3) := by
  have h : dropDigit.Runs (state (true :: false :: s) a n 0) (state s a n 0) 1 :=
    atom_runs _ _
  have hd := duplicate_runs s a n 0
  have hr := return_runs s a (2*n) 0
  rw [Nat.zero_add] at hd hr
  exact ((h.seq hd).seq hr).mono (by omega)

theorem grow_runs (s a : Word) (h n : ℕ) :
    grow.Runs (state (tokens h (last s)) a n 0) (state (last s) a (2^h*n) 0)
      (6*(2^h*n - n) + 4*h + 1) := by
  induction h generalizing n with
  | zero =>
    rw [pow_zero, one_mul, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    exact loop_stop (g := lowBit) rfl _
  | succ h ih =>
    have hr := Runs.loop_go (g := lowBit) rfl
      (double_runs (tokens h (last s)) a n) (ih (2*n))
    rw [pow_succ, Nat.mul_assoc (2 ^ h)]
    have hle : 2*n ≤ 2^h * (2*n) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    exact hr.mono (by omega)

theorem write_runs (s a : Word) (n k : ℕ) :
    writeDigits.Runs (state (tokens k s) a n 0) (io (tokens (k+n) s) a) (2*n + 1) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero]
    exact loop_stop (g := fromBuf) rfl _
  | succ n ih =>
    have h : (atom (fun _ => { idle with buffer := .pop, main := .push₂ true false })).Runs
        (state (tokens k s) a (n+1) 0) (state (tokens (k+1) s) a n 0) 1 := by
      simp only [state, List.replicate_succ]
      exact atom_runs _ _
    have hr := Runs.loop_go (g := fromBuf) rfl h (ih (k+1))
    rw [show k + (n+1) = k+1+n by omega]
    exact hr.mono (by omega)

theorem expand_runs (x : Tree) (h : ℕ) (s a : Word) :
    expand.Runs (io ((Tree.pair (.num (2^h)) x).bits ++ s) a)
      (io ((Tree.pair (.num (2^(2^h))) x).bits ++ s) a) (12 * 2^h) := by
  let u := x.bits ++ s
  have hstart : initial.Runs (io (false :: true :: tokens h (last u)) a)
      (state (tokens h (last u)) a 1 0) 1 := atom_runs _ _
  have hg := grow_runs u a h 1
  rw [mul_one] at hg
  have hw := write_runs (last u) a (2^h) 0
  rw [Nat.zero_add] at hw
  have he : finish.Runs (io (tokens (2^h) (last u)) a)
      (io (false :: true :: tokens (2^h) (last u)) a) 1 := atom_runs _ _
  have hr := ((hstart.seq hg).seq hw).seq he
  change expand.Runs
    (io (false :: true :: (((Tree.num (2^h)).bits ++ x.bits) ++ s)) a)
    (io (false :: true :: (((Tree.num (2^(2^h))).bits ++ x.bits) ++ s)) a) _
  rw [List.append_assoc, List.append_assoc, tokens_eq, tokens_eq]
  exact hr.mono (by have := Nat.lt_two_pow_self (n := h); omega)

end Expand

variable {I : Type} {X : I → Tree} {E q : I → ℕ}
  {A : I → Type} [∀ i, Pack (A i)] {v : ∀ i, A i}

/-- The compact initial tree can be written by the ordinary polynomial
compiler. The time for the long expansion is at most 12 times its length. -/
theorem P.powerPad (he : P X E) (hsmall : Small X E) :
    ∃ m : Machine, ∃ a : ℕ, ∀ i, ∀ s u : Word,
      m.Runs (io ((X i).bits ++ s) u)
        (io ((padded X (fun j => 2 ^ E j) i).bits ++ s) u)
        (((X i).width + 2)^a + 12 * 2^(E i)) := by
  have h : P X (padded X E) :=
    ((P.const X 2).npow he hsmall).raw.treePair (P.input X)
  obtain ⟨m, a, hm⟩ := h.bitMachine
  exact ⟨m.seq Expand.expand, a, fun i s u =>
    (hm i s u).seq (Expand.expand_runs _ _ _ _)⟩

/-- Cost of a computation with S = 2^h padding, separating precomputation,
expansion, and the main program. -/
def runCost (w S a k : ℕ) : ℕ := (w + 2)^a + 12 * S + (w + S + 5)^k

theorem P.powerPad_machine (hv : P (padded X (fun j => 2 ^ E j)) v)
    (he : P X E) (hsmall : Small X E) :
    ∃ m : Machine, ∃ a k : ℕ, ∀ i, ∀ s u : Word,
      m.Runs (io ((X i).bits ++ s) u) (io ((encode (v i)).bits ++ s) u)
        (runCost (X i).width (2^(E i)) a k) := by
  obtain ⟨m, a, hm⟩ := he.powerPad hsmall
  obtain ⟨n, k, hn⟩ := hv.bitMachine
  refine ⟨m.seq n, a, k, fun i s u => ?_⟩
  have h := hn i s u
  rw [width_padded] at h
  exact (hm i s u).seq h

theorem P.scaled_machine (hv : P (BinaryPT.scaled X q) v) (hq : P X q) :
    ∃ m : Machine, ∃ a k : ℕ, ∀ i, ∀ s u : Word,
      m.Runs (io ((X i).bits ++ s) u) (io ((encode (v i)).bits ++ s) u)
        (runCost (X i).width (BinaryPT.scaleBudget (q i)) a k) :=
  hv.powerPad_machine hq.bitSpan.scalePower hq.bitSpan_small.scalePower

#print axioms Expand.expand_runs
#print axioms P.powerPad_machine
#print axioms P.scaled_machine

end ECSolve.TraceCRT.BinaryPT
