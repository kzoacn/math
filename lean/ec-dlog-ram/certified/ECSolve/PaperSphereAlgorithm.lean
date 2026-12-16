import ECSolve.PaperSphereFinish

noncomputable section
namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity Digits ShortBox.Teich PaperRate PaperRate.LiftedSearch
open Signed TraceRead TraceCRT.BinaryPT
attribute [local instance] Pullback.colOrder
variable (D : CurveInput)

abbrev Payload := Columns.Payload (field D).K (width D)
abbrev Input := Chart.Input (field D).K

def prepare (C : Input D) (T : Payload D) :=
  RAM.chart (field D) (truncation D) (first (width_pos D)) C.a C.r C.s T.x (seeds D) T.c

def tables (T : Payload D) (t : Rows D) : Data D :=
  RAM.branchData (field D) (truncation D) (A D) (degree D) (depth D) (size_gt D)
    (word D) (forms (radix D) (width_pos D) T.h) t (fun m => (allLevel (A D) m).D)

/-- Additional charges for the outer interpolation, CRT, and lattice evaluations. -/
abbrev Accounting := Input D → Payload D → ℕ → ℕ → ℕ → Batch

def evaluate (account : Accounting D) : Eval D := fun C T lo hi J =>
  let t := prepare D C T
  let b := account C T lo hi J
  let z := finish D T.y t.val (tables D T t.val) lo hi J (t.cost+b.setup)
  (z.val,⟨z.cost,b.nodes⟩)

theorem evaluate_valid (account : Accounting D) (hr : ready D) :
    Valid D (evaluate D account) := by
  intro C hd hp hq u p T H lo hi J _ _ hJ
  let hz := seeds_ok D hr
  let U := Degree.family p hz
  have ht := Degree.positions p hz ((C.frame _).kernel (C.regular _ hd) (C.spans _) hp)
  have hx : T.x = U.x := funext H.x_eq
  have hy : T.y = U.y₀ := Degree.payload_y H hz
  let t := RAM.chart (field D) (truncation D) U.o U.F.a U.F.r U.F.s U.x U.z T.c
  have ht' : prepare D C T = t := by unfold prepare; rw [hx]; rfl
  have hΔ : U.F.curve.Δ ≠ 0 := hd
  have hh : ∀ i, T.h i ≤ 6*width D+2 := by rw [H.h_eq]; exact p.bound
  obtain ⟨f,hf⟩ := RAM.branch_correct (field D) (truncation D) (A D) (depth D)
    (radix D) (size_gt D) (word D) (width_pos D) T.h U T.c
    (fun m => (allLevel (A D) m).D) (fun _ => rfl) (d₀ := degree D) hr.2 hΔ
  dsimp only [evaluate]
  rw [ht',hy]
  exact finish_eq D t.val (tables D T t.val) lo hi J hr U T.c T.h f _ ht hh hJ
    (RAM.chart_spec (field D) (truncation D) U T.c hΔ).2.1 hf

def algorithm (account : Accounting D) := guarded D (evaluate D account)

theorem algorithm_correct (account : Accounting D) :
    Specification.correctPair D (algorithm D account).1.1 (algorithm D account).1.2 :=
  (guarded_correct D (evaluate D account) (evaluate_valid D account)).1

def valueAt (C : Input D) (T : Payload D) (lo hi J : ℕ) :=
  let t := prepare D C T
  (finish D T.y t.val (tables D T t.val) lo hi J t.cost).val

def testRange (C : Input D) (u : Fin 2 → ℤ) (lo hi : ℕ) :=
  let T := Columns.prepare C (radix D) (width_pos D) u
  if (List.range (radius (radix D) (width D)+1)).any
    (fun j => decide (valueAt D C T lo hi j ≠ 0)) then (1 : (field D).K) else 0

def tests (C : Input D) : Normalize.Driver.Prefixes (field D).K :=
  ⟨testRange D C 0 1,testRange D C Chart.Input.second 0⟩

def solve : Answer :=
  let X := oddInput D
  let m := oddModulus D
  complete D (Count.annihilator D)
    (if ready D then (Normalize.search X.P X.Q (width D) m (tests D)).pair
      else Bounds.finiteScan X m)

theorem scan_value (account : Accounting D) (C : Input D) (u : Fin 2 → ℤ) (lo hi : ℕ) :
    (read D (evaluate D account) C u lo hi).1 = testRange D C u lo hi := by
  unfold read testRange
  dsimp only
  generalize Columns.prepare C (radix D) (width_pos D) u = T
  generalize radius (radix D) (width D)+1 = n
  induction n with
  | zero => simp [scanAll]
  | succ n ih =>
    have he : (evaluate D account C T lo hi n).1 = valueAt D C T lo hi n := rfl
    rw [scanAll,List.range_succ,List.any_append]
    dsimp only
    rw [he,ih]
    split <;> simp_all

theorem erase (account : Accounting D) : (algorithm D account).1 = solve D := by
  have h : prefixes (reader D (evaluate D account)) = tests D := by
    funext C
    unfold prefixes tests
    exact congrArg₂ Normalize.Driver.Prefixes.mk
      (funext fun n => scan_value D account C 0 1 n)
      (funext fun n => scan_value D account C Chart.Input.second 0 n)
  unfold algorithm guarded solve
  split
  next hr =>
    rw [LiftedSearch.run,loggedOdd,ite_eq_left hr.1]
    dsimp only
    rw [(logged_spec _ _ _ _ _).1,h,ite_eq_left hr]
  next hn => simp only [ite_eq_right hn]

theorem correct : Specification.correctPair D (solve D).1 (solve D).2 := by
  let account : Accounting D := fun _ _ _ _ _ => ⟨0,[]⟩
  rw [← erase D account]
  exact algorithm_correct D account

end ECSolve.FineDigits.Sphere
