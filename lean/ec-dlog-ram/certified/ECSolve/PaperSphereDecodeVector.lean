import ECSolve.PaperSphereDriverFaithful

namespace ECSolve.FineDigits.Sphere.DriverSetup
open Primary TraceCRT.BinaryPT TraceCRT.BinaryCircle Columns
open scoped Columns.Bits
variable {α β : Type} {n : ℕ}

@[simp] theorem left_pair [Pack α] [Pack β] (x : α) (y : β) :
    (encode (x,y)).left = encode x := rfl
@[simp] theorem right_pair [Pack α] [Pack β] (x : α) (y : β) :
    (encode (x,y)).right = encode y := rfl
@[simp] theorem val_nat (x : ℕ) : (encode x).val = x := rfl

def item : Tree → ℕ → Tree
  | t,0 => t.left
  | t,n+1 => item t.right n

theorem item_list [Pack α] (xs : List α) (i : ℕ) (hi : i < xs.length) :
    item (encode xs) i = encode xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem item_ofFn [Pack α] (f : Fin n → α) (i : Fin n) :
    item (encode (List.ofFn f)) i.val = encode (f i) := by
  rw [item_list _ _ (by simp),List.getElem_ofFn]

def vector (f : Tree → α) (t : Tree) : Vector α n :=
  Vector.ofFn fun i => f (item t i.val)

theorem vector_eq [Pack α] {f : Tree → α} (hf : ∀ x, f (encode x) = x) (v : Vector α n) :
    vector f (encode v) = v := by
  change vector f (encode (List.ofFn v.get)) = v
  apply Vector.ext
  intro i hi
  rw [vector,Vector.getElem_ofFn,item_ofFn,hf]
  rfl

def table (f : Tree → α) (t : Tree) : Columns.Table α n :=
  ⟨vector f t.left,vector f t.right⟩

theorem table_eq [Pack α] {f : Tree → α} (hf : ∀ x, f (encode x) = x) (v : Columns.Table α n) :
    table f (encode v) = v := by
  change table f (encode (v.left,v.right)) = v
  rw [table,left_pair,right_pair,vector_eq hf,vector_eq hf]

def element (B : Presentation) (t : Tree) : B.K :=
  VectorField.ofFn B.modulus.cs fun i => ((item t i.val).val : ZMod B.p)

theorem element_eq (B : Presentation) (x : B.K) : element B (encode x) = x := by
  apply VectorField.E.ext
  intro i
  change (element B (encode (List.ofFn x.coeffs))).coeffs i = x.coeffs i
  rw [element,VectorField.coeffs_ofFn,item_ofFn,encode_zmod,Tree.val,ZMod.natCast_zmod_val]

def unit (B : Presentation) (t : Tree) : B.Kˣ :=
  let z := element B t
  if h : z ≠ 0 then Units.mk0 z h else 1

theorem unit_eq (B : Presentation) (x : B.Kˣ) : unit B (encode x) = x := by
  change unit B (encode x.val) = x
  simp only [unit,element_eq,x.ne_zero,ne_eq,not_false_eq_true,↓reduceDIte]
  exact Units.ext rfl

end ECSolve.FineDigits.Sphere.DriverSetup
