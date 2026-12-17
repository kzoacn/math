import ECSolve.PaperDownstreamBounds

/-! A vector RAM version of elimination. The supplied coordinate bijection
and its inverse are RAM addressing operations. The row and pivot are
materialized before the column loop, and each column score before its
coordinate loop. The charges count field operations and indexed loads
and stores at unit cost. -/
namespace ECSolve.Cubic
open Matrix TraceRead QuotientLinear QuotientLinear.Eliminate
variable {I J K : Type*} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]

abbrev Address (I : Type*) [Fintype I] := I ≃ Fin (Fintype.card I)

def pack (e : Address I) (x : I → K) : I → K :=
  let v := Vector.ofFn (fun i => x (e.symm i))
  fun i => v.get (e i)

omit [DecidableEq I] [Field K] [DecidableEq K] in
theorem pack_eq (e : Address I) (x : I → K) : pack e x = x := by
  funext i
  simp [pack,Vector.get]
  exact congrArg x (e.symm_apply_apply i)

def choose (r : I → K) (vs : List (I → K)) : I → K :=
  match vs.find? (fun v => decide (r ⬝ᵥ v ≠ 0)) with
  | none => 0
  | some v => (r ⬝ᵥ v)⁻¹ • v

theorem choose_eq (r : I → K) (vs : List (Column I K)) :
    choose r (vs.map Column.read) = pivot r vs := by
  simp only [choose,List.find?_map,Function.comp_def,pivot]
  cases vs.find? (fun v => decide (r ⬝ᵥ v.read ≠ 0)) <;> rfl

def reduceRow (e : Address I) (r : I → K) (vs : List (I → K)) :=
  let a := pack e r
  let u := pack e (choose a vs)
  vs.map fun x =>
    let c := a ⬝ᵥ x
    pack e (fun i => x i - c*u i)

theorem reduceRow_eq (e : Address I) (r : I → K) (vs : List (Column I K))
    {cs : List I} (hc : ∀ i, i ∈ cs) :
    reduceRow e r (vs.map Column.read) = (eliminate cs r vs).map Column.read := by
  simp only [reduceRow,pack_eq,choose_eq,eliminate,List.map_map,Function.comp_def,read_save hc]
  rfl

/-- One probe per column in the worst-case pivot search, another dot
product per update, and one vector allocation per resulting column. -/
def rowWork (n m : ℕ) := 64*(n+1)*(m+1)

def sweep (e : Address I) (M : J → I → K) (cs : List I) :
    List J → Run (List (I → K))
  | [] => ⟨cs.map (fun i => pack e (Pi.single i 1)),rowWork (Fintype.card I) cs.length⟩
  | j :: js =>
    let t := sweep e M cs js
    ⟨reduceRow e (M j) t.val,t.cost+rowWork (Fintype.card I) t.val.length⟩

theorem sweep_spec (e : Address I) (M : J → I → K) {cs : List I} (hc : ∀ i, i ∈ cs)
    (rs : List J) :
    (sweep e M cs rs).val = (kernel (Matrix.of M) cs rs).map Column.read ∧
    (sweep e M cs rs).cost = (rs.length+1)*rowWork (Fintype.card I) cs.length := by
  induction rs with
  | nil => simp [sweep,kernel,standard,Function.comp_def,pack_eq,read_save hc]
  | cons j js ih =>
    simp only [sweep,ih.1,ih.2,reduceRow_eq e _ _ hc,kernel,
      List.length_map,kernel_length,List.length_cons,Nat.succ_mul]
    exact ⟨rfl,trivial⟩

def solve (e : Address (Option I)) (M : J → I → K) (b : J → K) (rs : List J) (cs : List I) :
    Run (I → K) :=
  let t := sweep e (augment (Matrix.of M) b) (none :: cs.map some) rs
  let y := pack e (choose (Pi.single none 1) t.val)
  ⟨fun i => y (some i),t.cost+rowWork (Fintype.card (Option I)) t.val.length⟩

theorem solve_spec (e : Address (Option I)) (M : J → I → K) (b : J → K) (rs : List J)
    {cs : List I} (hc : ∀ i, i ∈ cs) :
    (solve e M b rs cs).val = (result M b rs cs).read ∧
    (solve e M b rs cs).cost ≤ (rs.length+2)*rowWork (cs.length+1) (cs.length+1) := by
  have ht := sweep_spec e (augment (Matrix.of M) b) (Cached.augmented_cover hc) rs
  have hn : Fintype.card I ≤ cs.length := by
    have he : cs.toFinset = Finset.univ := by ext i; simp [hc i]
    simpa [he] using cs.toFinset_card_le
  simp only [solve,ht.1,ht.2,pack_eq,choose_eq,result,Cached.particular_eq _ _ hc,
    Eliminate.solve,List.length_map,kernel_length,List.length_cons,Fintype.card_option]
  refine ⟨rfl,?_⟩
  rw [← Nat.succ_mul]
  unfold rowWork
  gcongr

end ECSolve.Cubic
