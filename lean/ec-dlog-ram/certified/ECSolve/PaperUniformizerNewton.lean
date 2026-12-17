import ECSolve.PaperUniformizerPowers

/-! Materialize both polynomial representatives once. At a scalar node
only Horner evaluations are needed. The integer Newton coefficients
are input cells, with one additional row for the uniformizer unit. -/
namespace ECSolve.FineDigits.Newton
open TraceRead Expand.Dense ECIdentity ECIdentity.Joint
variable {K α ι : Type*} [Field K] {M n a : ℕ}

def indices (n : ℕ) : List (Index n) :=
  none :: (((List.finRange n).map Sum.inl ++
    ((List.finRange n) ×ˢ (List.finRange n)).map Sum.inr).map some)

theorem indices_length (n : ℕ) : (indices n).length = n+n*n+1 := by
  simp [indices,List.length_product]

theorem indices_mem (i : Index n) : i ∈ indices n := by
  rcases i with _|i
  · exact List.mem_cons_self ..
  apply List.mem_cons_of_mem
  apply List.mem_map_of_mem
  rcases i with i|⟨i,j⟩
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
  · exact List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_product.mpr ⟨List.mem_finRange i,List.mem_finRange j⟩))

abbrev Key (α : Type*) (n : ℕ) := Option α × Index n

def keys (o : Order α) (n : ℕ) : List (Key α n) :=
  (none :: o.list.map some) ×ˢ indices n

theorem keys_length (o : Order α) (n : ℕ) :
    (keys o n).length = (o.list.length+1)*(n+n*n+1) := by
  simp only [keys,List.length_product,List.length_cons,List.length_map,indices_length]

theorem keys_mem (o : Order α) (i : Key α n) : i ∈ keys o n := by
  refine List.mem_product.mpr ⟨?_,indices_mem _⟩
  cases i.1 with
  | none => exact List.mem_cons_self ..
  | some j => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (o.full j))

def build (M : ℕ) (o : Order α) (xs : Option α → List K)
    (c : Option α → Index n → ℤ) :=
  tabulate (fun i : Key α n =>
    let p := powers M (xs i.1) (c i.1 i.2)
    ⟨(i,p.val),p.cost+12⟩) (keys o n)

def evaluate (z : K) (ps : List (Key α n × Pair K)) :=
  tabulate (fun i =>
    let p := specialize z i.2
    ⟨(i.1,p.val),p.cost+5⟩) ps

def tableWork (M b m n : ℕ) := 2+(m+1)*(n+n*n+1)*(powerWork M b+12+6)

def evalWork (M m n : ℕ) := 2+(m+1)*(n+n*n+1)*(14*(M+1)+7+5+6)

theorem build_cost (M : ℕ) (o : Order α) (xs : Option α → List K)
    (c : Option α → Index n → ℤ) {b : ℕ} (hb : ∀ j i, (c j i).natAbs.log2 ≤ b) :
    (build M o xs c).cost ≤ tableWork M b o.list.length n := by
  unfold tableWork
  rw [← keys_length]
  apply tabulate_cost
  exact fun i _ => Nat.add_le_add_right (powers_cost _ _ _ (hb i.1 i.2)) _

theorem evaluate_cost (M : ℕ) (o : Order α) (xs : Option α → List K)
    (c : Option α → Index n → ℤ) (z : K) :
    (evaluate z (build M o xs c).val).cost ≤ evalWork M o.list.length n := by
  have hl : (build M o xs c).val.length = (o.list.length+1)*(n+n*n+1) := by
    simp only [build,tabulate_val,List.length_map,keys_length]
  unfold evalWork
  rw [← hl]
  apply tabulate_cost
  intro i hi
  rw [build,tabulate_val] at hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact Nat.add_le_add_right (specialize_cost z M _ _) _

theorem evaluate_eq (o : Order α) (xs : Option α → List K)
    (U : Option α → (PowerSeries K)ˣ) (v : Option α → (Fin n → ℤ) → ℤ)
    (h : ∀ j, Dense.decode (xs j) = PowerSeries.trunc (M+1) (U j).val)
    (z : K) :
    (evaluate z (build M o xs (fun j => coeff (v j))).val).val =
      (keys o n).map (fun i =>
        (i,base z M (U i.1) (v i.1) i.2, dual z M (U i.1) (v i.1) i.2)) := by
  simp only [evaluate,build,tabulate_val,List.map_map,Function.comp_def,specialize_eq (h _)]

variable [DecidableEq α]

def get (t : List (Key α n × K × K)) (j : Option α) (i : Index n) : K × K :=
  (t.lookup (j,i)).getD (0,0)

theorem get_map (f : Key α n → K × K) (j : Option α) (i : Index n)
    {ks : List (Key α n)} (hm : (j,i) ∈ ks) :
    get (ks.map fun k => (k,f k)) j i = f (j,i) := by
  unfold get
  induction ks with
  | nil => simp at hm
  | cons k ks ih =>
    by_cases he : (j,i) = k
    · subst k; simp
    · simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr he] using
        ih ((List.mem_cons.mp hm).resolve_left he)

theorem get_eq (o : Order α) (xs : Option α → List K)
    (U : Option α → (PowerSeries K)ˣ) (v : Option α → (Fin n → ℤ) → ℤ)
    (h : ∀ j, Dense.decode (xs j) = PowerSeries.trunc (M+1) (U j).val)
    (z : K) (j : Option α) (i : Index n) :
    get (evaluate z (build M o xs (fun k => coeff (v k))).val).val j i =
      (base z M (U j) (v j) i, dual z M (U j) (v j) i) := by
  rw [evaluate_eq o xs U v h]
  exact get_map (fun k => (base z M (U k.1) (v k.1) k.2,
    dual z M (U k.1) (v k.1) k.2)) j i (keys_mem o _)

end ECSolve.FineDigits.Newton

namespace ECSolve.FineDigits.Newton
open TraceRead Expand Expand.Dense ECIdentity ECIdentity.Digits ECIdentity.Joint
attribute [local instance] Pullback.colOrder
variable {K ι : Type*} [Field K] {M n a : ℕ}
local instance slotEq (d : ℕ) : DecidableEq (EdgeSlot d) :=
  (slotOrder d).symm.injective.decidableEq

def inputs (a : ℕ) (unit : List K) (rows : List (List K)) : Option (Edge.Tag a) → List K :=
  let t := (slots a).list.zip rows
  fun j => j.elim unit (fun i => Degree.System.fetch t (.inr (.inl i)))

def tags (a : ℕ) := Order.map (tagOrder a) (Order.fin _)

theorem tags_length (a : ℕ) : (tags a).list.length = edgeTags a := by
  simp [tags,Order.map,Order.fin]

private theorem zip_map {α β : Type*} (xs : List α) (f : α → β) :
    xs.zip (xs.map f) = xs.map (fun i => (i,f i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [ih]

theorem inputs_eq (T : Family.Data (Col a) K) (c : Fin (Edge.labelCount a) → Kˣ)
    (ε : Degree.Signs a) {unit : List K} {V : (PowerSeries K)ˣ}
    (hu : Dense.decode unit = PowerSeries.trunc (M+1) V.val) (j : Option (Edge.Tag a)) :
    let b := pathBases (T.path ε) (T.seed ε) (TateAddition.unitMap PowerSeries.C ∘ c)
    let rows := Uniformizer.slotsAt M T.o T.F.a T.F.r T.F.s T.x T.z c ε
    Dense.decode (inputs a unit rows.val j) =
      PowerSeries.trunc (M+1) (j.elim V (bases b)).val := by
  cases j with
  | none => exact hu
  | some i =>
    let A := Family.input T.o T.F.a T.F.r T.F.s T.x T.z
    let z := Family.signs T.o T.z ε
    let f := fun i : EdgeSlot a => (A.quickRaw z T.o (fun j => (c j).val) M i).val
    have h := Degree.System.fetch_tabulate f ((slots a).full (.inr (.inl i)))
    unfold Degree.System.tabulate at h
    simp only [inputs,Uniformizer.slotsAt,tabulate_val,zip_map,Option.elim_some]
    rw [h]
    exact (T.input_rep ε M).quickRaw (T.seed ε) c _

variable [Fintype ι] [DecidableEq ι]

def nodeFromTable (r L : ℕ) (u : Index n → ℤ) (z : K)
    (t : List (Key (Tag ι a) n × K × K)) (x : Fin n → ℤ) :=
  let v := fun j => scalar (L^2+2) (fun i => (get t j i).1) (fun i => (get t j i).2) x
  scalar (L^2+2) (fun i => z ^ ((r:ℤ)*u i)) (fun i => (z ^ ((r:ℤ)*u i))⁻¹) x *
    v none * ∏ i, v (some i)

theorem nodeFromTable_eq (o : Order (Tag ι a)) (xs : Option (Tag ι a) → List K)
    (A : Bases (PowerSeries K) ι a) (V : (PowerSeries K)ˣ) (r L : ℕ)
    (u : (Fin n → ℤ) → ℤ) (e : Tag ι a → (Fin n → ℤ) → ℤ)
    (h : ∀ j, Dense.decode (xs j) = PowerSeries.trunc (M+1)
      (j.elim V (bases A)).val) (z : K) (x : Fin n → ℤ) :
    let c := fun j : Option (Tag ι a) => coeff (j.elim u e)
    nodeFromTable r L (coeff u) z (evaluate z (build M o xs c).val).val x =
      node A V r M L u e z x := by
  have hg := get_eq o xs (fun j => j.elim V (bases A)) (fun j => j.elim u e) h z
  simp only [nodeFromTable,hg,Option.elim_none,Option.elim_some,node]

end ECSolve.FineDigits.Newton
