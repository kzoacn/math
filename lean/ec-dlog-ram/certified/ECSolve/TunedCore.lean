import ECSolve.Integration

/-!
# A single program for all choices of the digit dimension

The input to this internal program contains the original problem, an odd
radix, and a dimension. The size estimate uses only B and (d+1)^(d+1).
In particular its exponent is fixed before the rounding policy is chosen.
-/

namespace ECSolve.Tuned
open Primary Bounds TraceCRT.BinaryPT

/-- The two numerical parameters of the evaluator are free here. -/
structure Engine where
  eval : Normalize.Evaluator
  pool : ℕ → ℕ → ℕ

structure Implements (E : Engine) : Prop where
  correct : ∀ (F : Presentation) {B d m : ℕ} (hd : 0 < d) (h : m < B^d),
    E.pool B d ≤ F.q → Odd B → Odd m →
    Normalize.Computes (Normalize.decode E.eval F B hd h) h
  cost : Normalize.Bits.PrefixCost E.eval
  bound : ∀ {I : Type} {X : I → Tree} {B d : I → ℕ}, Sized X B → Sized X d →
    Small X (fun i => 2 ^ d i) → Sized X (fun i => E.pool (B i) (d i))

def original : Engine := ⟨Degree.prefixValue,poolSize⟩

theorem original_verified (h : Scalar.PolynomialSolver Gauss.solve) : Implements original where
  correct := fun F _ _ _ hd h => Algorithm.computes F hd h
  cost := Normalize.Bits.degree_cost h
  bound := fun {_ _ _ _} hb hd hs => Sized.pool hb hd hs

/- A binary split replaces the interval routine by a finite scan on
every restricted family for which the field is too small. -/
section Programs
variable {E : Engine} {I : Type} {X : I → Tree} {D : I → CurveInput} {m B d : I → ℕ}

theorem two_power {k : ℕ} (hk : 0 < k) : 2^k ≤ (k+1)^(k+1) :=
  (Nat.pow_le_pow_left (by omega : 2 ≤ k+1) k).trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

theorem large_program (impl : Implements E) (hD : P X D) (hm : P X m)
    (hr : ∀ i, Ready (D i) (m i)) (hB : Sized X B) (hd : Sized X d)
    (hs : Small X (fun i => (d i+1)^(d i+1))) (hp : ∀ i, 0 < d i)
    (hb : ∀ i, Odd (B i)) (hroom : ∀ i, m i + 1 < B i ^ d i)
    (ht : ∀ i, E.pool (B i) (d i) ≤ (D i).q) :
    P X (fun i => Normalize.inputOdd (D i) (m i)) := by
  have hc := fun i => (Nat.lt_succ_self (m i)).trans (hroom i)
  have cb := impl.cost.callback (InputBits.presentation hD) hB hd hs hp hm hc hroom
  exact Normalize.Bits.inputOdd_program hD hm hd.program hd.small hb hc (fun i => (hr i).odd)
    (fun i => (hr i).cast) (fun i => (hr i).base)
    (fun i => impl.correct _ (hp i) (hc i) (ht i) (hb i) (hr i).odd) cb

theorem odd_program (impl : Implements E) (hD : P X D) (hm : P X m)
    (hr : ∀ i, Ready (D i) (m i)) (hB : Sized X B) (hd : Sized X d)
    (hs : Small X (fun i => (d i+1)^(d i+1))) (hp : ∀ i, 0 < d i)
    (hb : ∀ i, Odd (B i)) (hroom : ∀ i, m i + 1 < B i ^ d i) :
    P X (fun i => Normalize.inputOdd (D i) (m i)) := by
  have ht := impl.bound hB hd (hs.mono (fun i => two_power (hp i)))
  have hq := InputBits.order (InputBits.presentation hD)
  apply (ht.program.nle hq).branch
  · let s := TraceCRT.BinaryPT.Sub.restrict X
      (fun i => decide (E.pool (B i) (d i) ≤ (D i).q) = true)
    exact large_program impl (hD.pull s) (hm.pull s) (fun i => hr _) (hB.pull s) (hd.pull s)
      (hs.pull s) (fun _ => hp _) (fun _ => hb _) (fun _ => hroom _)
      (fun i => of_decide_eq_true i.2)
  · let s := TraceCRT.BinaryPT.Sub.restrict X
      (fun i => decide (E.pool (B i) (d i) ≤ (D i).q) = false)
    have sq := (ht.small.pull s).mono (g := fun i => (D i.val).q) (fun i => (lt_of_not_ge (of_decide_eq_false i.2)).le)
    have sm := ((Small.const _ 2).mul sq.succ).mono (g := fun i => m i.1) fun i => (hr i.1).size
    exact (scan_program (hD.pull s) (hm.pull s) sm).congr fun i => finiteScan_eq (hr i.1)

end Programs

structure Job where
  D : CurveInput
  B : ℕ
  d : ℕ
  hd : 0 < d
  hb : Odd B
  cap : oddModulus D + 1 < B^d

namespace Job

def fast (E : Engine) (i : Job) : Answer :=
  let A := oddInput i.D
  let m := oddModulus i.D
  let h := (Nat.lt_succ_self m).trans i.cap
  (Normalize.search A.P A.Q i.d m
    (Normalize.decode E.eval A.presentation i.B i.hd h)).pair

def odd (E : Engine) (i : Job) : Answer :=
  if E.pool i.B i.d ≤ (oddInput i.D).q then fast E i
  else finiteScan (oddInput i.D) (oddModulus i.D)

def run (E : Engine) (i : Job) : Answer :=
  complete i.D (Count.annihilator i.D) (odd E i)

variable {E : Engine}

theorem odd_eq (impl : Implements E) (i : Job) : odd E i = projectedAnswer i.D := by
  have hr := projected_ready i.D
  rw [odd]
  split
  · next hp =>
      have h := (Nat.lt_succ_self (oddModulus i.D)).trans i.cap
      exact Normalize.inputOdd_of_search (oddInput i.D) i.hb h hr.odd hr.cast hr.base
        (impl.correct _ i.hd h hp i.hb hr.odd)
  exact finiteScan_eq hr

theorem run_eq (impl : Implements E) (i : Job) : run E i = Algorithm.run i.D := by
  rw [Algorithm.run_eq,run,odd_eq impl]
  rfl

def code (i : Job) : Tree := encode (i.D,i.B,i.d)

def scale (B d : ℕ) : ℕ := B + (d+1)^(d+1)

def budget (i : Job) := scale i.B i.d

def span (i : Job) := 2^i.budget.size

def word := padded code span

theorem budget_le (i : Job) : budget i ≤ span i :=
  (Nat.lt_size_self _).le

theorem budget_small : Small word budget :=
  (Small.padding code span).mono budget_le

theorem data : P word (fun i => (i.D,i.B,i.d)) :=
  (P.input code).pad span

theorem radix : Sized word B :=
  ⟨data.snd.fst,budget_small.mono fun _ => Nat.le_add_right ..⟩

theorem blocks : Small word (fun i => (i.d+1)^(i.d+1)) :=
  budget_small.mono fun _ => Nat.le_add_left ..

theorem dimension : Sized word d := by
  refine ⟨data.snd.snd,blocks.mono fun i => ?_⟩
  exact (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

theorem program (impl : Implements E) : P word (run E) := by
  have f : TraceCRT.BinaryPT.Sub CurveInput.word word Job.D := data.fst.raw
  have hv := projected_pt.pull f
  have hz : P word (fun i => projectedAnswer i.D) := by
    exact odd_program impl (D := oddInput ∘ D) hv.fst hv.snd (fun i => projected_ready i.D)
      radix dimension blocks Job.hd Job.hb Job.cap
  exact (Program.complete data.fst (Count.annihilator_pt.pull f) hz).congr fun i =>
    (congrArg (complete i.D (Count.annihilator i.D)) (odd_eq impl i)).symm

end Job
end ECSolve.Tuned
