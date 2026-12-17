import ECSolve.PaperSphereDecodeVector

namespace ECSolve.FineDigits.Sphere.DriverSetup
open Primary TraceCRT.BinaryPT Columns Normalize
open scoped Columns.Bits
variable {n : ℕ} (B : Presentation)

def chart (t : Tree) : Option (Chart.Input B.K) :=
  let a := element B t.left
  let r := element B t.right.left
  let s := element B t.right.right.left
  let x := element B t.right.right.right.left
  let y := element B t.right.right.right.right
  if h : a ≠ 0 ∧ s ≠ 0 ∧ x ≠ 0 ∧ cubic a r s x y = 0 then
    some ⟨a,r,s,x,y,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

theorem chart_eq (C : Chart.Input B.K) :
    chart B (encode (Normalize.Bits.data C)) = some C := by
  simp only [chart,Normalize.Bits.data,left_pair,right_pair,element_eq]
  rw [dite_eq_left ⟨C.ha,C.hs,C.hx,C.onCurve⟩]

def entry (t : Tree) : Entry B.K :=
  ⟨element B t.left, element B t.right.left, element B t.right.right⟩

theorem entry_eq (u : Entry B.K) : entry B (encode u) = u := by
  change entry B (encode (u.w,u.x,u.y)) = u
  simp only [entry,left_pair,right_pair,element_eq]

def shift (t : Tree) : Trial n := ⟨min t.val (6*n+2),by omega⟩

theorem shift_eq (u : Trial n) : shift (encode u) = u := by
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ u.isLt)

def payload (t : Tree) : Columns.Payload B.K n :=
  ⟨table shift t.left,table (entry B) t.right.left,table (unit B) t.right.right.left,
    table (table (unit B)) t.right.right.right⟩

theorem payload_eq (u : Columns.Payload B.K n) : payload B (encode u) = u := by
  change payload B (encode (u.ks,u.entries,u.single,u.pairs)) = u
  simp only [payload,left_pair,right_pair,table_eq shift_eq,table_eq (entry_eq B),
    table_eq (unit_eq B),table_eq (table_eq (unit_eq B))]

def mode (t : Tree) : Mode :=
  match t.val with
  | 0 => .ordinary
  | 1 => .identity
  | 2 => .same
  | 3 => .opposite
  | _ => .outside

theorem mode_eq (u : Mode) : mode (encode u) = u := by cases u <;> rfl

def answer : Tree → Option ℕ
  | .num _ => none
  | .pair t _ => some t.val

theorem answer_eq (u : Option ℕ) : answer (encode u) = u := by cases u <;> rfl

variable (D : CurveInput)

def parseFront (t : Tree) : Option (Front D) :=
  if t.left.val = 0 then some (.inl (t.right.left.val,answer t.right.right))
  else
    let u := t.right
    (chart (field D) u.right.right.left).map fun C =>
      .inr (mode u.left,u.right.left.val,C,payload (field D) u.right.right.right.left,
        payload (field D) u.right.right.right.right)

theorem parseFront_eq (z : Front D) :
    parseFront D (representation D z) = some z := by
  rcases z with ⟨r,u⟩ | ⟨m,n,C,t,s⟩
  · simp only [parseFront,representation,left_pair,right_pair,answer_eq,encode_bool,
      Bool.toNat_false,Tree.val,↓reduceIte,encode_nat]
  · simp only [parseFront,representation,left_pair,right_pair,chart_eq,payload_eq,
      mode_eq,encode_bool,Bool.toNat_true,Tree.val,one_ne_zero,↓reduceIte,encode_nat,Option.map_some]

end ECSolve.FineDigits.Sphere.DriverSetup
