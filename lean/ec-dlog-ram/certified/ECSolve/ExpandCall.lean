import ECSolve.ExpandProgram

/-!
# List interface for one scalar query

The one-unit charge in queryOracle counts one oracle call on a list
of scalar values and a request.  It does not price its implementation,
including the index lookups below.  The function itself is supplied by
the phase solver and the encoding of the input field.
-/

namespace ECSolve.Expand

open ECIdentity ECIdentity.Digits
open ECIdentity.Reassembly (Encoding)
open ECSolve.TraceRead (Run)

variable {L : Type*} [Field L] {B d : ℕ} {w : Word B d}

def lookup (d : ℕ) (xs : List L) (i : EdgeSlot d) : L :=
  xs[(slotOrder d).symm i |>.val]?.getD 0

theorem lookup_map (b : EdgeSlot d → L) :
    lookup d ((slots d).list.map b) = b := by
  funext i
  let t := (slotOrder d).symm i
  have ht : t.val < ((slots d).list.map b).length := by
    simp only [List.length_map, Dense.Order.length, edge_slot_count]
    exact t.isLt
  change (((slots d).list.map b)[t.val]?).getD 0 = _
  rw [List.getElem?_eq_getElem ht]
  simp [slots, Dense.Order.map, Dense.Order.fin, t]

def queryOracle (run : Scalar.Solver) (E : Encoding L) (v : Pullback.Forms B d)
    (K : ℕ) (u : Word B d) (xs : List L) (r : Request w) : Run L :=
  ⟨explicitReply run E v K u (lookup d xs) r, 1⟩

theorem queryOracle_eq (run : Scalar.Solver) (E : Encoding L) (v : Pullback.Forms B d)
    (K : ℕ) (u : Word B d) (b : EdgeSlot d → L) (r : Request w) :
    (queryOracle run E v K u ((slots d).list.map b) r).val =
      explicitReply run E v K u b r := by
  simp only [queryOracle, lookup_map]

end ECSolve.Expand
