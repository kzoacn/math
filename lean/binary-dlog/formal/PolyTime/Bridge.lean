/-
The bridge from the single-tape statement `BinaryDLP.PolynomialTime` to
`ComplexityTheory.IsPolyTime BinaryDLP.binaryDiscreteLog`: `Correct` is single-valued, and a
`Turing.FinTM2` machine with five stacks decodes the bitstring blocks, simulates the single-tape
machine one stack step per tape step, and re-encodes the output, within
`4 n + 3 (n + 2)^k + 10` steps on an encoded input of length `n`. Mathlib's `Turing.TM1to0` and
`Turing.TM2to1` relate the machine models without step counts and are not used.
-/
import PolyTime.Spec

namespace BinaryDLP

open Polynomial Turing ComplexityTheory

/-! ### `Correct` is single-valued -/

/-- Two answers for the same triple agree: the period and the exponent are least elements, and
the two branches of `Answer` exclude each other. -/
theorem Answer.unique {f g h : Polynomial (ZMod 2)} {u v : List Bool} (hu : Answer f g h u)
    (hv : Answer f g h v) : u = v := by
  obtain ⟨e, he, hpe, hme, hu⟩ := hu
  obtain ⟨d, hd, hpd, hmd, hv⟩ := hv
  obtain rfl : e = d := le_antisymm (hme d hd hpd) (hmd e he hpe)
  rcases hu with ⟨i, -, hi, hmi, rfl⟩ | ⟨hn, -, rfl⟩ <;>
    rcases hv with ⟨j, -, hj, hmj, rfl⟩ | ⟨hm, -, rfl⟩
  · rw [le_antisymm (hmi j hj) (hmj i hi)]
  · exact (hm i hi).elim
  · exact (hn j hj).elim
  · rfl

/-- `Correct w` holds for at most one output. -/
theorem Correct.unique {w u v : List Bool} (hu : Correct w u) (hv : Correct w v) : u = v := by
  by_cases e : ∃ n cs xs ys, Valid n cs xs ys ∧ w = cs ++ xs ++ ys
  · obtain ⟨n, cs, xs, ys, hval, rfl⟩ := e
    exact Answer.unique (hu.2 n cs xs ys hval rfl) (hv.2 n cs xs ys hval rfl)
  · exact (hu.1.mpr e).trans (hv.1.mpr e).symm


/-! ### The bridge: a stack machine simulating the single-tape machine -/

namespace Bridge

variable {a s : ℕ}

/-- The tape symbol of a bit, as in `tape`: `1` for `false`, `2` for `true`; `0` is blank. -/
def symbol (a : ℕ) (b : Bool) : Fin (a+3) := if b then 2 else 1

theorem symbol_ne_default (b : Bool) : symbol a b ≠ default := by
  cases b <;> simp [symbol, Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < a + 3 by omega)]

/-- The bit of a nonblank symbol. -/
def bit (x : Fin (a+3)) : Bool := decide (x = 2)

theorem bit_symbol (b : Bool) : bit (symbol a b) = b := by
  cases b <;> simp [bit, symbol, Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < a + 3 by omega),
    Nat.mod_eq_of_lt (show 2 < a + 3 by omega)]

/-- The stacks of the simulating machine: input, output, the two halves of the tape, scratch. -/
inductive Stk
  | inp | out | left | right | tmp
  deriving DecidableEq

-- Written out rather than derived: Mathlib's `Fintype` deriving handler at the `v4.34.1` pin
-- produces a proof for this enumeration that fails to elaborate.
instance : Fintype Stk where
  elems := {.inp, .out, .left, .right, .tmp}
  complete x := by cases x <;> simp

/-- Stack alphabets: bits on the input and output stacks, tape symbols elsewhere. -/
abbrev Γ' (a : ℕ) : Stk → Type
  | .inp => Bool
  | .out => Bool
  | .left => Fin (a+3)
  | .right => Fin (a+3)
  | .tmp => Fin (a+3)

/-- Labels of the simulating machine; `run q` simulates the single-tape machine in state `q`. -/
inductive Lab (s : ℕ)
  | decode | transfer | start | run (q : Fin (s+1)) | drain | collect0 | collect | output
  deriving DecidableEq, Fintype

/-- Internal registers: the symbol under the head, the next state, a flag. -/
structure St (a s : ℕ) where
  head : Fin (a+3)
  nxt : Fin (s+1)
  flag : Bool
  deriving Fintype

/-- The initial register values. -/
def init : St a s := ⟨default, default, false⟩

/-- Stacks given by their five contents. -/
def mkStk (i o : List Bool) (lf rt tp : List (Fin (a+3))) : ∀ k, List (Γ' a k)
  | .inp => i
  | .out => o
  | .left => lf
  | .right => rt
  | .tmp => tp

theorem mkStk_inp (i o : List Bool) (lf rt tp : List (Fin (a+3))) :
    mkStk i o lf rt tp .inp = i := rfl
theorem mkStk_out (i o : List Bool) (lf rt tp : List (Fin (a+3))) :
    mkStk i o lf rt tp .out = o := rfl
theorem mkStk_left (i o : List Bool) (lf rt tp : List (Fin (a+3))) :
    mkStk i o lf rt tp .left = lf := rfl
theorem mkStk_right (i o : List Bool) (lf rt tp : List (Fin (a+3))) :
    mkStk i o lf rt tp .right = rt := rfl
theorem mkStk_tmp (i o : List Bool) (lf rt tp : List (Fin (a+3))) :
    mkStk i o lf rt tp .tmp = tp := rfl

theorem update_inp (i o : List Bool) (lf rt tp : List (Fin (a+3))) (x : List Bool) :
    Function.update (mkStk i o lf rt tp) .inp x = mkStk x o lf rt tp := by
  funext k; cases k <;> rfl
theorem update_out (i o : List Bool) (lf rt tp : List (Fin (a+3))) (x : List Bool) :
    Function.update (mkStk i o lf rt tp) .out x = mkStk i x lf rt tp := by
  funext k; cases k <;> rfl
theorem update_left (i o : List Bool) (lf rt tp : List (Fin (a+3))) (x : List (Fin (a+3))) :
    Function.update (mkStk i o lf rt tp) .left x = mkStk i o x rt tp := by
  funext k; cases k <;> rfl
theorem update_right (i o : List Bool) (lf rt tp : List (Fin (a+3)))
    (x : List (Fin (a+3))) :
    Function.update (mkStk i o lf rt tp) .right x = mkStk i o lf x tp := by
  funext k; cases k <;> rfl
theorem update_tmp (i o : List Bool) (lf rt tp : List (Fin (a+3))) (x : List (Fin (a+3))) :
    Function.update (mkStk i o lf rt tp) .tmp x = mkStk i o lf rt x := by
  funext k; cases k <;> rfl

attribute [simp] mkStk_inp mkStk_out mkStk_left mkStk_right mkStk_tmp
  update_inp update_out update_left update_right update_tmp

/-- Does the transition move left? -/
def isLeft : Option (Fin (s+1) × TM0.Stmt (Fin (a+3))) → Bool
  | some (_, .move .left) => true
  | _ => false

/-- Does the transition move right? -/
def isRight : Option (Fin (s+1) × TM0.Stmt (Fin (a+3))) → Bool
  | some (_, .move .right) => true
  | _ => false

/-- The symbol written by the transition, else the current one. -/
def written : Option (Fin (s+1) × TM0.Stmt (Fin (a+3))) → Fin (a+3) → Fin (a+3)
  | some (_, .write x), _ => x
  | _, h => h

/-- The state the transition goes to. -/
def target : Option (Fin (s+1) × TM0.Stmt (Fin (a+3))) → Fin (s+1)
  | some (q, _) => q
  | none => default

open TM2.Stmt in
/-- The program. Phases: decode the input blocks `[true, b, false]` onto the scratch stack,
move them onto the right stack, load the head, run the single-tape machine with the two tape
halves on the `left` and `right` stacks, then drain the left stack, collect the nonblank
symbols of head and right stack onto the scratch stack, and write their blocks to the output. -/
def prog (M : TM0.Machine (Fin (a+3)) (Fin (s+1))) : Lab s → TM2.Stmt (Γ' a) (Lab s) (St a s)
  | .decode =>
    pop .inp (fun v o => { v with flag := o.isSome }) <|
    branch (·.flag)
      (pop .inp (fun v o => { v with head := symbol a (o.getD false) }) <|
       pop .inp (fun v _ => v) <|
       push .tmp (·.head) <|
       goto fun _ => .decode)
      (goto fun _ => .transfer)
  | .transfer =>
    pop .tmp (fun v o => { v with flag := o.isSome, head := o.getD default }) <|
    branch (·.flag)
      (push .right (·.head) <| goto fun _ => .transfer)
      (goto fun _ => .start)
  | .start =>
    pop .right (fun v o => { v with head := o.getD default }) <| goto fun _ => .run 0
  | .run q =>
    load (fun v => { v with nxt := target (M q v.head) }) <|
    branch (fun v => (M q v.head).isNone) (goto fun _ => .drain) <|
    branch (fun v => isLeft (M q v.head))
      (push .right (·.head) <|
       pop .left (fun v o => { v with head := o.getD default }) <|
       goto fun v => .run v.nxt) <|
    branch (fun v => isRight (M q v.head))
      (push .left (·.head) <|
       pop .right (fun v o => { v with head := o.getD default }) <|
       goto fun v => .run v.nxt) <|
    load (fun v => { v with head := written (M q v.head) v.head }) <|
    goto fun v => .run v.nxt
  | .drain =>
    pop .left (fun v o => { v with flag := o.isSome }) <|
    branch (·.flag) (goto fun _ => .drain) (goto fun _ => .collect0)
  | .collect0 => push .right (·.head) <| goto fun _ => .collect
  | .collect =>
    pop .right (fun v o => { v with flag := o.isSome, head := o.getD default }) <|
    branch (·.flag)
      (branch (fun v => decide (v.head ≠ default))
        (push .tmp (·.head) <| goto fun _ => .collect)
        (goto fun _ => .collect))
      (goto fun _ => .output)
  | .output =>
    pop .tmp (fun v o => { v with flag := o.isSome, head := o.getD default }) <|
    branch (·.flag)
      (push .out (fun _ => false) <| push .out (fun v => bit v.head) <| push .out (fun _ => true) <|
       goto fun _ => .output)
      (load (fun _ => init) halt)

/-- The bundled machine. -/
def tm (M : TM0.Machine (Fin (a+3)) (Fin (s+1))) : FinTM2 where
  K := Stk
  k₀ := .inp
  k₁ := .out
  Γ := Γ' a
  Λ := Lab s
  main := .decode
  σ := St a s
  initialState := init
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := prog M

theorem initList_tm (M : TM0.Machine (Fin (a+3)) (Fin (s+1))) (l : List Bool) :
    initList (tm M) l =
      (⟨some .decode, init, mkStk l [] [] [] []⟩ : TM2.Cfg (Γ' a) (Lab s) (St a s)) := by
  show (⟨some .decode, init, _⟩ : TM2.Cfg (Γ' a) (Lab s) (St a s)) = _
  congr 1
  funext k; cases k <;> rfl

theorem haltList_tm (M : TM0.Machine (Fin (a+3)) (Fin (s+1))) (l : List Bool) :
    haltList (tm M) l =
      (⟨none, init, mkStk [] l [] [] []⟩ : TM2.Cfg (Γ' a) (Lab s) (St a s)) := by
  show (⟨none, init, _⟩ : TM2.Cfg (Γ' a) (Lab s) (St a s)) = _
  congr 1
  funext k; cases k <;> rfl

theorem step_tm (M : TM0.Machine (Fin (a+3)) (Fin (s+1))) :
    (tm M).step = TM2.step (prog M) := rfl

/-! #### Single steps -/

section Steps

variable (M : TM0.Machine (Fin (a+3)) (Fin (s+1)))

theorem flipBind_some {α : Type*} (f : α → Option α) (x : α) :
    flip bind f (some x) = f x := rfl

theorem iter_one {α : Type*} {f : α → Option α} {x y : α} (h : f x = some y) :
    (flip bind f)^[1] (some x) = some y := h

theorem iter_trans {α : Type*} {f : α → α} {m n : ℕ} {x y z : α} (h₁ : f^[m] x = y)
    (h₂ : f^[n] y = z) : f^[n + m] x = z := by
  rw [Function.iterate_add_apply, h₁, h₂]

theorem headD_eq_headI {Γ : Type*} [Inhabited Γ] (l : List Γ) :
    l.head?.getD default = l.headI := by
  cases l <;> rfl

theorem step_decode_cons (v : St a s) (b : Bool) (i o : List Bool) (lf rt tp : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some .decode, v, mkStk (true :: b :: false :: i) o lf rt tp⟩ =
      some ⟨some .decode, { v with head := symbol a b, flag := true },
        mkStk i o lf rt (symbol a b :: tp)⟩ := by
  simp [prog]

theorem step_decode_nil (v : St a s) (o : List Bool) (lf rt tp : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some .decode, v, mkStk [] o lf rt tp⟩ =
      some ⟨some .transfer, { v with flag := false }, mkStk [] o lf rt tp⟩ := by
  simp [prog]

theorem step_transfer_cons (v : St a s) (x : Fin (a+3)) (i o : List Bool)
    (lf rt tp : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some .transfer, v, mkStk i o lf rt (x :: tp)⟩ =
      some ⟨some .transfer, { v with head := x, flag := true }, mkStk i o lf (x :: rt) tp⟩ := by
  simp [prog]

theorem step_transfer_nil (v : St a s) (i o : List Bool) (lf rt : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some .transfer, v, mkStk i o lf rt []⟩ =
      some ⟨some .start, { v with head := default, flag := false }, mkStk i o lf rt []⟩ := by
  simp [prog]

theorem step_start (v : St a s) (i o : List Bool) (lf rt tp : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some .start, v, mkStk i o lf rt tp⟩ =
      some ⟨some (.run 0), { v with head := rt.head?.getD default },
        mkStk i o lf rt.tail tp⟩ := by
  simp [prog]

theorem step_run_halt {q : Fin (s+1)} {v : St a s} (h : M q v.head = none)
    (S : ∀ k, List (Γ' a k)) :
    TM2.step (prog M) ⟨some (.run q), v, S⟩ =
      some ⟨some .drain, { v with nxt := default }, S⟩ := by
  simp [prog, h, target]

theorem step_run_left {q q' : Fin (s+1)} {v : St a s} (h : M q v.head = some (q', .move .left))
    (i o : List Bool) (lf rt tp : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some (.run q), v, mkStk i o lf rt tp⟩ =
      some ⟨some (.run q'), { v with head := lf.head?.getD default, nxt := q' },
        mkStk i o lf.tail (v.head :: rt) tp⟩ := by
  simp [prog, h, isLeft, target]

theorem step_run_right {q q' : Fin (s+1)} {v : St a s}
    (h : M q v.head = some (q', .move .right)) (i o : List Bool) (lf rt tp : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some (.run q), v, mkStk i o lf rt tp⟩ =
      some ⟨some (.run q'), { v with head := rt.head?.getD default, nxt := q' },
        mkStk i o (v.head :: lf) rt.tail tp⟩ := by
  simp [prog, h, isLeft, isRight, target]

theorem step_run_write {q q' : Fin (s+1)} {v : St a s} {x : Fin (a+3)}
    (h : M q v.head = some (q', .write x)) (i o : List Bool) (lf rt tp : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some (.run q), v, mkStk i o lf rt tp⟩ =
      some ⟨some (.run q'), { v with head := x, nxt := q' }, mkStk i o lf rt tp⟩ := by
  simp [prog, h, isLeft, isRight, written, target]

theorem step_drain_cons (v : St a s) (x : Fin (a+3)) (i o : List Bool)
    (lf rt tp : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some .drain, v, mkStk i o (x :: lf) rt tp⟩ =
      some ⟨some .drain, { v with flag := true }, mkStk i o lf rt tp⟩ := by
  simp [prog]

theorem step_drain_nil (v : St a s) (i o : List Bool) (rt tp : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some .drain, v, mkStk i o [] rt tp⟩ =
      some ⟨some .collect0, { v with flag := false }, mkStk i o [] rt tp⟩ := by
  simp [prog]

theorem step_collect0 (v : St a s) (i o : List Bool) (lf rt tp : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some .collect0, v, mkStk i o lf rt tp⟩ =
      some ⟨some .collect, v, mkStk i o lf (v.head :: rt) tp⟩ := by
  simp [prog]

theorem step_collect_blank (v : St a s) (i o : List Bool) (lf rt tp : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some .collect, v, mkStk i o lf (default :: rt) tp⟩ =
      some ⟨some .collect, { v with head := default, flag := true }, mkStk i o lf rt tp⟩ := by
  simp [prog]

theorem step_collect_cons (v : St a s) {x : Fin (a+3)} (hx : x ≠ default) (i o : List Bool)
    (lf rt tp : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some .collect, v, mkStk i o lf (x :: rt) tp⟩ =
      some ⟨some .collect, { v with head := x, flag := true }, mkStk i o lf rt (x :: tp)⟩ := by
  have hx' : ¬ x = 0 := by simpa using hx
  simp [prog, hx']

theorem step_collect_nil (v : St a s) (i o : List Bool) (lf tp : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some .collect, v, mkStk i o lf [] tp⟩ =
      some ⟨some .output, { v with head := default, flag := false }, mkStk i o lf [] tp⟩ := by
  simp [prog]

theorem step_output_cons (v : St a s) (x : Fin (a+3)) (i o : List Bool)
    (lf rt tp : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some .output, v, mkStk i o lf rt (x :: tp)⟩ =
      some ⟨some .output, { v with head := x, flag := true },
        mkStk i (true :: bit x :: false :: o) lf rt tp⟩ := by
  simp [prog]

theorem step_output_nil (v : St a s) (i o : List Bool) (lf rt : List (Fin (a+3))) :
    TM2.step (prog M) ⟨some .output, v, mkStk i o lf rt []⟩ =
      some ⟨none, init, mkStk i o lf rt []⟩ := by
  simp [prog]

end Steps

/-! #### The phases -/

/-- The input encoding of a word: each bit `b` becomes the block `[true, b, false]`. -/
def enc (w : List Bool) : List Bool := w.flatMap fun b => [true, b, false]

theorem enc_nil : enc [] = [] := rfl

theorem enc_cons (b : Bool) (w : List Bool) : enc (b :: w) = true :: b :: false :: enc w := rfl

theorem length_enc (w : List Bool) : (enc w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [enc_cons, List.length_cons]; simp only [List.length_cons, ih]; omega

theorem bitEncode_eq : ∀ w : List Bool, BitstringEncoding.bitEncode w = enc w
  | [] => rfl
  | b :: w => by
    change BitstringEncoding.delimit (BitstringEncoding.bitEncode b) ++
      BitstringEncoding.bitEncode w = _
    rw [bitEncode_eq w]
    rfl

theorem flatMap_map_symbol (out : List Bool) :
    (out.map (symbol a)).flatMap (fun x => [true, bit x, false]) = enc out := by
  induction out with
  | nil => rfl
  | cons b out ih => simp [enc, List.flatMap_cons, bit_symbol, ih]

section Phases

variable (M : TM0.Machine (Fin (a+3)) (Fin (s+1)))

theorem decode_run (w : List Bool) : ∀ (v : St a s) (o : List Bool) (lf rt tp : List (Fin (a+3))),
    ∃ v' : St a s, (flip bind (TM2.step (prog M)))^[w.length + 1]
      (some ⟨some .decode, v, mkStk (enc w) o lf rt tp⟩) =
      some ⟨some .transfer, v', mkStk [] o lf rt ((w.map (symbol a)).reverse ++ tp)⟩ := by
  induction w with
  | nil =>
    intro v o lf rt tp
    exact ⟨{ v with flag := false }, by
      simp only [enc_nil, List.length_nil, zero_add, Function.iterate_one, flipBind_some,
        step_decode_nil, List.map_nil, List.reverse_nil, List.nil_append]⟩
  | cons b w ih =>
    intro v o lf rt tp
    obtain ⟨v', hv'⟩ :=
      ih { v with head := symbol a b, flag := true } o lf rt (symbol a b :: tp)
    refine ⟨v', ?_⟩
    rw [List.length_cons, Function.iterate_succ_apply, flipBind_some, enc_cons, step_decode_cons,
      hv']
    simp

theorem transfer_run (t : List (Fin (a+3))) :
    ∀ (v : St a s) (i o : List Bool) (lf rt : List (Fin (a+3))),
    ∃ v' : St a s, (flip bind (TM2.step (prog M)))^[t.length + 1]
      (some ⟨some .transfer, v, mkStk i o lf rt t⟩) =
      some ⟨some .start, v', mkStk i o lf (t.reverse ++ rt) []⟩ := by
  induction t with
  | nil =>
    intro v i o lf rt
    exact ⟨{ v with head := default, flag := false }, by
      simp only [List.length_nil, zero_add, Function.iterate_one, flipBind_some,
        step_transfer_nil, List.reverse_nil, List.nil_append]⟩
  | cons x t ih =>
    intro v i o lf rt
    obtain ⟨v', hv'⟩ := ih { v with head := x, flag := true } i o lf (x :: rt)
    refine ⟨v', ?_⟩
    rw [List.length_cons, Function.iterate_succ_apply, flipBind_some, step_transfer_cons, hv']
    simp

theorem run_step {q : Fin (s+1)} {T : Tape (Fin (a+3))} {v : St a s} {lf rt : List (Fin (a+3))}
    (hv : v.head = T.head) (hl : ListBlank.mk lf = T.left) (hr : ListBlank.mk rt = T.right)
    {q' : Fin (s+1)} {T' : Tape (Fin (a+3))} (hstep : TM0.step M ⟨q, T⟩ = some ⟨q', T'⟩) :
    ∃ (v' : St a s) (lf' rt' : List (Fin (a+3))),
      TM2.step (prog M) ⟨some (.run q), v, mkStk [] [] lf rt []⟩ =
        some ⟨some (.run q'), v', mkStk [] [] lf' rt' []⟩ ∧
      v'.head = T'.head ∧ ListBlank.mk lf' = T'.left ∧ ListBlank.mk rt' = T'.right ∧
      lf'.length + rt'.length ≤ lf.length + rt.length + 1 := by
  obtain ⟨h, L, R⟩ := T
  simp only at hv hl hr
  subst hv hl hr
  cases hM : M q v.head with
  | none => simp [TM0.step, hM] at hstep
  | some p =>
    obtain ⟨q₁, st⟩ := p
    cases st with
    | move d =>
      cases d with
      | left =>
        simp [TM0.step, hM, Tape.move] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        refine ⟨_, _, _, step_run_left M hM [] [] lf rt [], ?_, ?_, ?_, ?_⟩
        · exact headD_eq_headI lf
        · simp
        · simp
        · simp only [List.length_tail, List.length_cons]; omega
      | right =>
        simp [TM0.step, hM, Tape.move] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        refine ⟨_, _, _, step_run_right M hM [] [] lf rt [], ?_, ?_, ?_, ?_⟩
        · exact headD_eq_headI rt
        · simp
        · simp
        · simp only [List.length_tail, List.length_cons]; omega
    | write x =>
      simp [TM0.step, hM, Tape.write] at hstep
      obtain ⟨rfl, rfl⟩ := hstep
      exact ⟨_, _, _, step_run_write M hM [] [] lf rt [], rfl, rfl, rfl, Nat.le_succ _⟩

theorem run_iter (j : ℕ) : ∀ {q : Fin (s+1)} {T : Tape (Fin (a+3))} {v : St a s}
    {lf rt : List (Fin (a+3))} {q' : Fin (s+1)} {T' : Tape (Fin (a+3))},
    v.head = T.head → ListBlank.mk lf = T.left → ListBlank.mk rt = T.right →
    (fun z : Option (TM0.Cfg (Fin (a+3)) (Fin (s+1))) => z.bind (TM0.step M))^[j]
      (some ⟨q, T⟩) = some ⟨q', T'⟩ →
    ∃ (v' : St a s) (lf' rt' : List (Fin (a+3))),
      (flip bind (TM2.step (prog M)))^[j] (some ⟨some (.run q), v, mkStk [] [] lf rt []⟩) =
        some ⟨some (.run q'), v', mkStk [] [] lf' rt' []⟩ ∧
      v'.head = T'.head ∧ ListBlank.mk lf' = T'.left ∧ ListBlank.mk rt' = T'.right ∧
      lf'.length + rt'.length ≤ lf.length + rt.length + j := by
  induction j with
  | zero =>
    intro q T v lf rt q' T' hv hl hr hrun
    simp only [Function.iterate_zero, id, Option.some.injEq, TM0.Cfg.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨v, lf, rt, rfl, hv, hl, hr, le_refl _⟩
  | succ j ih =>
    intro q T v lf rt q' T' hv hl hr hrun
    rw [Function.iterate_succ_apply] at hrun
    change (fun z : Option (TM0.Cfg (Fin (a+3)) (Fin (s+1))) => z.bind (TM0.step M))^[j]
      (TM0.step M ⟨q, T⟩) = _ at hrun
    cases hstep : TM0.step M ⟨q, T⟩ with
    | none =>
      rw [hstep, Function.iterate_fixed rfl] at hrun
      exact absurd hrun (by simp)
    | some c =>
      obtain ⟨q₁, T₁⟩ := c
      rw [hstep] at hrun
      obtain ⟨v₁, lf₁, rt₁, hs, hv₁, hl₁, hr₁, hlen₁⟩ := run_step M hv hl hr hstep
      obtain ⟨v', lf', rt', hs', hv', hl', hr', hlen'⟩ := ih hv₁ hl₁ hr₁ hrun
      refine ⟨v', lf', rt', ?_, hv', hl', hr', by omega⟩
      rw [Function.iterate_succ_apply, flipBind_some, hs, hs']

theorem drain_run (lf : List (Fin (a+3))) :
    ∀ (v : St a s) (i o : List Bool) (rt tp : List (Fin (a+3))),
    (flip bind (TM2.step (prog M)))^[lf.length + 1]
      (some ⟨some .drain, v, mkStk i o lf rt tp⟩) =
      some ⟨some .collect0, { v with flag := false }, mkStk i o [] rt tp⟩ := by
  induction lf with
  | nil =>
    intro v i o rt tp
    simp only [List.length_nil, zero_add, Function.iterate_one, flipBind_some, step_drain_nil]
  | cons x lf ih =>
    intro v i o rt tp
    rw [List.length_cons, Function.iterate_succ_apply, flipBind_some, step_drain_cons, ih]

theorem collect_run (rt : List (Fin (a+3))) :
    ∀ (v : St a s) (i o : List Bool) (lf tp : List (Fin (a+3))),
    ∃ v' : St a s, (flip bind (TM2.step (prog M)))^[rt.length + 1]
      (some ⟨some .collect, v, mkStk i o lf rt tp⟩) =
      some ⟨some .output, v',
        mkStk i o lf [] ((rt.filter fun x => decide (x ≠ default)).reverse ++ tp)⟩ := by
  induction rt with
  | nil =>
    intro v i o lf tp
    exact ⟨{ v with head := default, flag := false }, by
      simp only [List.length_nil, zero_add, Function.iterate_one, flipBind_some,
        step_collect_nil, List.filter_nil, List.reverse_nil, List.nil_append]⟩
  | cons x rt ih =>
    intro v i o lf tp
    by_cases hx : x = default
    · subst hx
      obtain ⟨v', hv'⟩ := ih { v with head := default, flag := true } i o lf tp
      refine ⟨v', ?_⟩
      rw [List.length_cons, Function.iterate_succ_apply, flipBind_some, step_collect_blank, hv']
      simp
    · obtain ⟨v', hv'⟩ := ih { v with head := x, flag := true } i o lf (x :: tp)
      refine ⟨v', ?_⟩
      rw [List.length_cons, Function.iterate_succ_apply, flipBind_some, step_collect_cons M v hx,
        hv']
      have hx' : ¬ x = 0 := by simpa using hx
      simp [hx']

theorem output_run (t : List (Fin (a+3))) :
    ∀ (v : St a s) (i o : List Bool) (lf rt : List (Fin (a+3))),
    (flip bind (TM2.step (prog M)))^[t.length + 1]
      (some ⟨some .output, v, mkStk i o lf rt t⟩) =
      some ⟨none, init,
        mkStk i ((t.reverse.flatMap fun x => [true, bit x, false]) ++ o) lf rt []⟩ := by
  induction t with
  | nil =>
    intro v i o lf rt
    simp only [List.length_nil, zero_add, Function.iterate_one, flipBind_some, step_output_nil,
      List.reverse_nil, List.flatMap_nil, List.nil_append]
  | cons x t ih =>
    intro v i o lf rt
    rw [List.length_cons, Function.iterate_succ_apply, flipBind_some, step_output_cons, ih]
    simp

end Phases

/-! #### Blank tails -/

theorem eq_append_replicate_of_mk_eq {Γ : Type*} [Inhabited Γ] {l m : List Γ}
    (h : ListBlank.mk l = ListBlank.mk m) (hm : (default : Γ) ∉ m) :
    ∃ n, l = m ++ List.replicate n default := by
  rcases Quotient.exact' h with ⟨n, hn⟩ | ⟨n, hn⟩
  · cases n with
    | zero => exact ⟨0, by simpa using hn.symm⟩
    | succ n =>
      exact absurd (hn ▸ List.mem_append_right l (List.mem_replicate.mpr ⟨by omega, rfl⟩)) hm
  · exact ⟨n, hn⟩

theorem filter_append_replicate {Γ : Type*} [Inhabited Γ] [DecidableEq Γ] (m : List Γ)
    (hm : (default : Γ) ∉ m) (n : ℕ) :
    (m ++ List.replicate n default).filter (fun x => decide (x ≠ default)) = m := by
  induction m with
  | nil =>
    induction n with
    | zero => rfl
    | succ n _ => simp [List.replicate_succ]
  | cons x m _ =>
    simp only [List.mem_cons, not_or] at hm
    simp [Ne.symm hm.1]
    exact fun y hy e => hm.2 (e ▸ hy)

theorem default_not_mem_map_symbol (out : List Bool) :
    (default : Fin (a+3)) ∉ out.map (symbol a) := by
  simp only [List.mem_map, not_exists, not_and]
  intro b _ h
  exact symbol_ne_default b h

theorem tape_head (w : List Bool) : (tape (a := a) w).head = (w.map (symbol a)).headI := rfl

theorem tape_left (w : List Bool) : (tape (a := a) w).left = ListBlank.mk [] := rfl

theorem tape_right (w : List Bool) :
    (tape (a := a) w).right = ListBlank.mk (w.map (symbol a)).tail := rfl



/-! #### The whole computation -/

section Main

variable (M : TM0.Machine (Fin (a+3)) (Fin (s+1)))

theorem total_run {k : ℕ}
    (hM : ∀ w : List Bool, ∃ j ≤ (w.length+2)^k, ∃ (q : Fin (s+1)) (out : List Bool),
      (fun z : Option (TM0.Cfg (Fin (a+3)) (Fin (s+1))) =>
        z.bind (TM0.step M))^[j] (some ⟨0,tape w⟩) = some ⟨q,tape out⟩ ∧
      TM0.step M ⟨q,tape out⟩ = none ∧ Correct w out) (w : List Bool) :
    ∃ n ≤ 4 * (enc w).length + 3 * ((enc w).length + 2)^k + 10,
      (flip bind (TM2.step (prog M)))^[n]
        (some ⟨some .decode, init, mkStk (enc w) [] [] [] []⟩) =
        some ⟨none, init, mkStk [] (enc (binaryDiscreteLog w)) [] [] []⟩ := by
  obtain ⟨j, hj, q, out, hrun, hhalt, hcorr⟩ := hM w
  rw [Correct.unique (correct_binaryDiscreteLog ⟨out, hcorr⟩) hcorr]
  -- decode the input blocks onto the scratch stack
  obtain ⟨v₁, h₁⟩ := decode_run M w init [] [] [] []
  rw [List.append_nil] at h₁
  -- move them onto the right stack
  obtain ⟨v₂, h₂⟩ := transfer_run M (w.map (symbol a)).reverse v₁ [] [] [] []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, List.length_map] at h₂
  -- load the head
  have h₃ := iter_one (step_start M v₂ [] [] [] (w.map (symbol a)) [])
  -- simulate the single-tape machine
  have hv₀ : ({ v₂ with head := (w.map (symbol a)).head?.getD default } : St a s).head =
      (tape (a := a) w).head := by
    rw [tape_head]; exact headD_eq_headI _
  obtain ⟨v₃, lf₃, rt₃, h₄, hv₃, hl₃, hr₃, hlen₃⟩ :=
    run_iter M j hv₀ (tape_left w).symm (tape_right w).symm hrun
  -- the halting transition
  have hM₃ : M q v₃.head = none := by
    rw [hv₃]
    have := hhalt
    simp only [TM0.step, Option.map_eq_none_iff] at this
    exact this
  have h₅ := iter_one (step_run_halt M hM₃ (mkStk [] [] lf₃ rt₃ []))
  -- drain the left stack
  have h₆ := drain_run M lf₃ { v₃ with nxt := default } [] [] rt₃ []
  -- collect the nonblank symbols of head and right stack onto the scratch stack
  have h₇ :=
    iter_one (step_collect0 M { v₃ with nxt := default, flag := false } [] [] [] rt₃ [])
  obtain ⟨v₈, h₈⟩ :=
    collect_run M (v₃.head :: rt₃) { v₃ with nxt := default, flag := false } [] [] [] []
  have hmk : ListBlank.mk (v₃.head :: rt₃) = ListBlank.mk (out.map (symbol a)) := by
    rw [← ListBlank.cons_mk, hr₃, hv₃]
    exact Tape.mk'_right₀ _ _
  obtain ⟨m, hm⟩ := eq_append_replicate_of_mk_eq hmk (default_not_mem_map_symbol out)
  have hfilter := filter_append_replicate (out.map (symbol a)) (default_not_mem_map_symbol out) m
  rw [← hm] at hfilter
  rw [hfilter, List.append_nil, List.length_cons] at h₈
  have hlenout : out.length ≤ rt₃.length + 1 := by
    have := congrArg List.length hm
    simp only [List.length_cons, List.length_append, List.length_map, List.length_replicate] at this
    omega
  -- write the output blocks
  have h₉ := output_run M (out.map (symbol a)).reverse v₈ [] [] [] []
  rw [List.reverse_reverse, flatMap_map_symbol, List.append_nil, List.length_reverse,
    List.length_map] at h₉
  -- assemble
  refine ⟨_, ?_, iter_trans h₁ (iter_trans h₂ (iter_trans h₃ (iter_trans h₄
    (iter_trans h₅ (iter_trans h₆ (iter_trans h₇ (iter_trans h₈ h₉)))))))⟩
  -- the step bound
  rw [length_enc]
  have hpow : (w.length + 2)^k ≤ (3 * w.length + 2)^k := Nat.pow_le_pow_left (by omega) k
  simp only [List.length_nil, List.length_tail, List.length_map] at hlen₃
  generalize (w.length + 2)^k = P at hj hpow
  generalize (3 * w.length + 2)^k = Q at hpow ⊢
  omega

/-- A run of the simulating machine from the input `enc w` to the output `enc w'` in `n ≤ m`
steps, as a `TM2OutputsInTime`. -/
def outputsInTime {l l' : List Bool} {n m : ℕ} (hle : n ≤ m) {w w' : List Bool}
    (hl : l = enc w) (hl' : l' = enc w')
    (h : (flip bind (TM2.step (prog M)))^[n]
      (some ⟨some .decode, init, mkStk (enc w) [] [] [] []⟩) =
      some ⟨none, init, mkStk [] (enc w') [] [] []⟩) :
    TM2OutputsInTime (tm M) l (some l') m := by
  subst hl hl'
  refine ⟨⟨n, ?_⟩, hle⟩
  show _ = some _
  rw [step_tm, initList_tm, haltList_tm]
  exact h

theorem eval_time (k N : ℕ) :
    Polynomial.eval N (Polynomial.C 4 * Polynomial.X +
      Polynomial.C 3 * (Polynomial.X + Polynomial.C 2)^k + Polynomial.C 10) =
      4 * N + 3 * (N + 2)^k + 10 := by
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow]

end Main

end Bridge

/--
The bridge between the two machine models: a `Turing.TM0` machine that halts within
$(|w|+2)^k$ steps on every word `w` yields a `Turing.FinTM2` machine computing the same
function within a polynomial number of steps on the bitstring encoding, which triples the
input length. The stack machine `Bridge.tm M` decodes the input blocks, keeps the two halves of
the tape on two stacks with the scanned symbol in a register, simulates each single-tape step
in one step, and re-encodes the output; on an encoded input of length $n$ it halts within
$4n + 3(n+2)^k + 10$ steps. Mathlib's `Turing.TM1to0` and `Turing.TM2to1` carry no step
counts, so nothing there applies directly.
-/
theorem isPolyTime_binaryDiscreteLog_of_polynomialTime (h : PolynomialTime) :
    IsPolyTime binaryDiscreteLog := by
  obtain ⟨a, s, k, M, hM⟩ := h
  have key := Bridge.total_run M hM
  unfold IsPolyTime IsPolyTimeWithEncoding
  refine ⟨{
    tm := Bridge.tm M
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 3 * (Polynomial.X + Polynomial.C 2)^k +
      Polynomial.C 10
    outputsFun := fun w => Bridge.outputsInTime M ?_ ((List.map_id _).trans (Bridge.bitEncode_eq w))
      ((List.map_id _).trans (Bridge.bitEncode_eq _)) (key w).choose_spec.2 }⟩
  rw [Bridge.eval_time]
  show (key w).choose ≤ 4 * (BitstringEncoding.bitEncode w).length +
    3 * ((BitstringEncoding.bitEncode w).length + 2)^k + 10
  rw [Bridge.bitEncode_eq]
  exact (key w).choose_spec.1

end BinaryDLP
