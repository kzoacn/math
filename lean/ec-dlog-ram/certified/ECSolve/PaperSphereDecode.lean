import ECSolve.PaperSphereDecodePayload

namespace ECSolve.FineDigits.Sphere.DriverSetup
open Primary PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT TraceRead
variable (D : CurveInput)

/-- Parse the guard, radix, column count, and the chart plus both
payloads (or the short-order answer). The field presentation is the
one already carried by the explicit curve input. -/
def parse (t : Tree) : Option (Bool × ℕ × ℕ × Front D) :=
  let r := t.right.right
  (parseFront D r.right.right).map fun z => (t.left.val != 0,r.left.val,r.right.left.val,z)

theorem parse_eq : parse D (encode (startData D)) =
    some (decide (ready D),radix D,LiftedSearch.width D,front D) := by
  simp only [parse,startData,header,prepared,left_pair,right_pair,encode_tree,parseFront_eq,Option.map_some]
  cases decide (ready D) <;> rfl

/-- Tree.readBits consumes one bit pair per iteration. Each of the
two payloads has O(a²) entries, with scans for nested column indices
and coefficient positions. The field charge includes the cubic check
and binary powering to recover inverses of the unit entries. -/
def decodeWork (length n a : ℕ) :=
  32*(length+1) + 65536*(3*a+1)^5*(n+1)^8

def decode (bits : List Bool) : Run (Option (Bool × ℕ × ℕ × Front D)) :=
  ⟨(Tree.readBits bits).head?.bind (parse D),
    decodeWork bits.length (bitSpan D.q) (LiftedSearch.width D)⟩

theorem decode_eq :
    (decode D (encode (startData D)).bits).val =
      some (decide (ready D),radix D,LiftedSearch.width D,front D) := by
  rw [decode,Tree.readBits_single]
  exact parse_eq D

def decodeSteps := (decode D (encode (startData D)).bits).cost

theorem decode_budget : ∃ k, ∀ T : CurveInput, decodeSteps T ≤ overhead k (bitSpan T.q) := by
  obtain ⟨a,ha⟩ := start_program.width
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  have hi := (((Low.const 42).mul hn).add (Low.const 25)).pow a
  have ht := (Low.const 32).mul (((Low.const 2).mul hi).add (Low.const 1))
  have hw := (((Low.const 3).mul Low.width_low).add (Low.const 1)).pow 5
  obtain ⟨k,hk⟩ := ht.add (((Low.const 65536).mul hw).mul ((hn.add (Low.const 1)).pow 8))
  refine ⟨k,fun T => le_trans ?_ (hk 0 _ (bitSpan_gt_one _))⟩
  have hq := Nat.size_le_size (Nat.le_pow_clog (by decide : 1 < 2) T.q)
  rw [Nat.size_pow] at hq
  have h : T.word.width+2 ≤ 42*bitSpan T.q+25 := by
    have := T.width_le
    unfold bitSpan
    omega
  unfold decodeSteps decode decodeWork
  dsimp only
  rw [Tree.bits_length]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ ((ha T).trans (Nat.pow_le_pow_left h _))) _)) _

end ECSolve.FineDigits.Sphere.DriverSetup
