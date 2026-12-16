import ECSolve.TraceCRTMachine
import Mathlib.Computability.TuringMachine.Tape

/-!
# Constant-overhead simulation on a fixed number of tapes

The alphabet on every tape consists of blank, 0 and 1. Each transition
reads the currently scanned cells. On each tape it can write a symbol,
move left or right by one cell, or leave that tape unchanged. The machine
uses Mathlib's two-sided tapes with blank tails.

A stack step takes six transitions. The first pair inspects two positions
and restores the heads. Four further instructions per tape suffice for all
stack edits, including pushing two bits and removing two bits.
-/

namespace ECSolve.TraceCRT.BinaryPT.MultiTape

open Turing StackVM

inductive Channel where
  | main | aux | buffer | marks | work (i : Fin 64)
  deriving Fintype, DecidableEq

theorem channel_count : Fintype.card Channel = 68 := by decide

abbrev Symbol := Option Bool
abbrev Tapes := Channel → Tape Symbol
abbrev Read := Channel → Symbol

inductive Cmd where
  | stay | left | right | write (b : Symbol)
  deriving Fintype, DecidableEq

def Cmd.act : Cmd → Tape Symbol → Tape Symbol
  | .stay, t => t
  | .left, t => t.move .left
  | .right, t => t.move .right
  | .write b, t => t.write b

abbrev Control (Q : Type) := Q → Read → Option (Q × (Channel → Cmd))
abbrev Config (Q : Type) := Q × Tapes

theorem finite_table (Q : Type) [Finite Q] : Finite (Control Q) := inferInstance

def heads (t : Tapes) : Read := fun i => (t i).head
def act (a : Channel → Cmd) (t : Tapes) : Tapes := fun i => (a i).act (t i)

def step {Q : Type} (δ : Control Q) (c : Config Q) : Option (Config Q) :=
  (δ c.1 (heads c.2)).map (fun r => (r.1, act r.2 c.2))

def Steps {Q : Type} (δ : Control Q) (n : ℕ) (c d : Config Q) : Prop :=
  (fun z : Option (Config Q) => z.bind (step δ))^[n] (some c) = some d

theorem Steps.trans {Q : Type} {δ : Control Q} {n m : ℕ} {c d e : Config Q}
    (h : Steps δ n c d) (h' : Steps δ m d e) : Steps δ (n+m) c e := by
  unfold Steps at *
  rw [Nat.add_comm, Function.iterate_add_apply, h, h']

/-- The first tape carries the entire word. The other tapes start blank.
The same convention is required of the final configuration. -/
def word (w : List Bool) : Tape Symbol := Tape.mk₁ (w.map some)

def loaded (w : List Bool) : Tapes
  | .main => word w
  | _ => word []

/-- State zero is the initial state. Only successful machine transitions
are counted, and the final configuration has no successor. -/
def Within {s : ℕ} (δ : Control (Fin (s+1))) (x y : List Bool) (t : ℕ) : Prop :=
  ∃ j ≤ t, ∃ q : Fin (s+1), Steps δ j (0, loaded x) (q, loaded y) ∧
    step δ (q, loaded y) = none

theorem Within.mono {s : ℕ} {δ : Control (Fin (s+1))} {x y : List Bool} {b c : ℕ}
    (h : Within δ x y b) (hle : b ≤ c) : Within δ x y c := by
  obtain ⟨j, hj, hr⟩ := h
  exact ⟨j, hj.trans hle, hr⟩

private theorem read_word (w : Word) : (word w).head = w.head? := by cases w <;> rfl

private theorem read_next (w : Word) : ((word w).move .right).head = w.tail.head? := by
  cases w with
  | nil => rfl
  | cons _ w => cases w <;> rfl

private theorem push (b : Bool) (w : Word) :
    ((word w).move .left).write (some b) = word (b :: w) := by
  unfold word Tape.mk₁ Tape.mk₂
  rw [Tape.move_left_mk', Tape.write_mk', ListBlank.tail_cons]
  rfl

private theorem pop (w : Word) : ((word w).write none).move .right = word w.tail := by
  have hb : (default : ListBlank Symbol).cons default = default :=
    ListBlank.cons_head_tail default
  change ((Tape.mk' default (ListBlank.mk (w.map some))).write default).move .right = _
  rw [Tape.write_mk', Tape.move_right_mk', ListBlank.head_cons, ListBlank.tail_cons, hb]
  cases w <;> rfl

private theorem replace (b : Bool) (w : Word) :
    (word w).write (some b) = word (b :: w.tail) := by cases w <;> rfl

def cmd₁ : Edit → Cmd
  | .keep => .stay
  | .pop | .pop₂ => .write none
  | .push _ | .push₂ .. => .left
  | .replace b => .write (some b)

def cmd₂ : Edit → Cmd
  | .pop | .pop₂ => .right
  | .push b | .push₂ _ b => .write (some b)
  | _ => .stay

def cmd₃ : Edit → Cmd
  | .pop₂ => .write none
  | .push₂ .. => .left
  | _ => .stay

def cmd₄ : Edit → Cmd
  | .pop₂ => .right
  | .push₂ b _ => .write (some b)
  | _ => .stay

def four (e : Edit) (t : Tape Symbol) :=
  (cmd₄ e).act ((cmd₃ e).act ((cmd₂ e).act ((cmd₁ e).act t)))

theorem four_word (e : Edit) (w : Word) : four e (word w) = word (e.apply w) := by
  cases e <;> simp only [four, cmd₁, cmd₂, cmd₃, cmd₄, Cmd.act, Edit.apply, push, pop, replace]

def channel {A : Type} (s : Bank A) : Channel → A
  | .main => s.main
  | .aux => s.aux
  | .buffer => s.buffer
  | .marks => s.marks
  | .work i => s.work i

def asBank {A : Type} (f : Channel → A) : Bank A :=
  ⟨f .main, f .aux, f .buffer, f .marks, fun i => f (.work i)⟩

def tapes (s : Store) : Tapes := fun i => word (channel s i)

theorem tapes_io (w : Word) : tapes (io w []) = loaded w := by
  funext i
  cases i <;> rfl

theorem channel_perform (s : Store) (a : Action) (i : Channel) :
    channel (perform s a) i = (channel a i).apply (channel s i) := by cases i <;> rfl

def view (x y : Read) : View := asBank fun i => (x i, y i)

theorem view_tapes (s : Store) :
    view (heads (tapes s)) (heads (fun i => (tapes s i).move .right)) = observe s := by
  simp only [view, heads, tapes, read_word, read_next]
  rfl

/-- The phase and all stored observations are finite. No tape enters
the control state. -/
inductive Phase (Q : Type) where
  | start (q : Option Q)
  | look (q : Q) (x : Read)
  | first (q : Option Q) (a : Action)
  | second (q : Option Q) (a : Action)
  | third (q : Option Q) (a : Action)
  | fourth (q : Option Q) (a : Action)
  deriving Fintype

instance (m : Machine) : Finite (Phase m.Q) := by
  let _ := Fintype.ofFinite m.Q
  exact Fintype.finite (inferInstance : Fintype (Phase m.Q))

def control (m : Machine) : Control (Phase m.Q)
  | .start none, _ => none
  | .start (some q), _x => some (.look q _x, fun _ => .right)
  | .look q x, y =>
    let z := m.trans q (view x y)
    some (.first z.1 z.2, fun _ => .left)
  | .first q a, _ => some (.second q a, fun i => cmd₁ (channel a i))
  | .second q a, _ => some (.third q a, fun i => cmd₂ (channel a i))
  | .third q a, _ => some (.fourth q a, fun i => cmd₃ (channel a i))
  | .fourth q a, _ => some (.start q, fun i => cmd₄ (channel a i))

def cfg (m : Machine) (s : m.State) : Config (Phase m.Q) :=
  (.start s.1, tapes s.2)

theorem inspect (m : Machine) (q : m.Q) (s : Store) :
    let z := m.trans q (observe s)
    Steps (control m) 2 (cfg m (some q, s)) (.first z.1 z.2, tapes s) := by
  let t : Tapes := fun i => (tapes s i).move .right
  have ht : (fun i => (t i).move .left) = tapes s := by
    funext i
    exact Tape.move_right_left _
  let z := m.trans q (view (heads (tapes s)) (heads t))
  have h : Steps (control m) 2 (cfg m (some q, s))
      (.first z.1 z.2, fun i => (t i).move .left) := rfl
  rw [ht] at h
  unfold z t at h
  rw [view_tapes] at h
  exact h

theorem edit (m : Machine) (q : Option m.Q) (a : Action) (s : Store) :
    Steps (control m) 4 (.first q a, tapes s) (cfg m (q, perform s a)) := by
  have h : Steps (control m) 4 (.first q a, tapes s)
      (.start q, fun i => four (channel a i) (tapes s i)) := rfl
  have he : (fun i => four (channel a i) (tapes s i)) = tapes (perform s a) := by
    funext i
    simp only [tapes, four_word, channel_perform]
  rw [he] at h
  exact h

theorem six_steps (m : Machine) (q : m.Q) (s : Store) :
    Steps (control m) 6 (cfg m (some q, s)) (cfg m (m.step (some q, s))) :=
  (inspect m q s).trans (edit m _ _ s)

theorem simulate_executes {m : Machine} {s : m.State} {t : Store} {b : ℕ}
    (h : m.Executes s t b) :
    ∃ j ≤ 6*b, Steps (control m) j (cfg m s) (cfg m (none, t)) := by
  induction h with
  | done => exact ⟨0, Nat.zero_le _, rfl⟩
  | @next q s t b _ ih =>
    obtain ⟨j, hj, hs⟩ := ih
    exact ⟨6 + j, by omega, (six_steps m q s).trans hs⟩

#print axioms six_steps
#print axioms simulate_executes

end ECSolve.TraceCRT.BinaryPT.MultiTape
