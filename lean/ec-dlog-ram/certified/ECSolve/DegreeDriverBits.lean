import ECSolve.DegreeCacheBits
import ECSolve.DegreeValue
import ECSolve.FamilyDriverBits
import ECSolve.ExpandPData

/-!
# Bit programs for the reconstruction outside individual branch sums

The system has exponentially many columns in the number of digits.
Its dimensions and all computation up to the per-branch prefix rows
fit the polynomial budget when the digit and precision bounds do.
-/

namespace ECSolve.Degree.Bits

open TraceCRT.BinaryPT ECIdentity ECIdentity.Digits ECSolve.QuotientLinear
open ECIdentity.Reassembly (Encoding)
open scoped ECSolve.Columns.Bits

variable {I : Type} {X : I → Tree} {d B : I → ℕ}

theorem cube (hpos : ∀ i, 0 < d i) (hs : Small X (fun i => (d i+1)^(d i+1))) :
    Small X (fun i => 2^d i) := by
  apply hs.mono
  intro i
  exact (Nat.pow_le_pow_left (Nat.succ_le_succ (hpos i)) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))

theorem branchCount (hs : Small X (fun i => 2^d i)) :
    Small X (fun i => 2^(labels (Col (d i))).length) := by
  apply (hs.pow_const_mul 3).mono
  intro i
  change 2^(Columns.indices (d i)).length ≤ _
  rw [Columns.indices_length]
  exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

theorem systemOrder (b : Bounds.Sized X B) (s : Bounds.Sized X d)
    (hs : Small X (fun i => 2^d i)) :
    Bounds.Sized X (fun i => order (B i) (d i) (netBudget (B i) (d i))) :=
  (b.cutoff s hs).next.times (((Bounds.Sized.c X 4).times s).plus (s.times (b.pow 2)))

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]
    {a r s : ∀ i, K i} {D : ∀ i, Columns.Payload (K i) (d i)}
    {w u : ∀ i, Word (B i) (d i)} {pool : ∀ i, List (K i)}
    {E : ∀ i, Encoding (K i)} {run : Scalar.Solver}

def initial {L : Type} [Field L] [DecidableEq L] {n : ℕ}
    (pool : List L) (hd : 0 < n) (a r s : L) (D : Columns.Payload L n)
    (k : ℕ) (ε : Signs n) :=
  let z := Degree.seeds n pool
  let o := first hd
  let J := Family.input o a r s D.x z
  J.ordered (Family.signs o z ε) o (fun j => (D.c j).val) k

omit [∀ i, DecidableEq (K i)] in
theorem input (b : Bounds.Sized X B) (t : Bounds.Sized X d)
    (hs : Small X (fun i => 2^d i)) (hpos : ∀ i, 0 < d i)
    (hw : PF X w) (hu : PF X u) (hD : P X D) :
    Expand.Bits.Input X (fun i => Bounds.precision (B i) (d i)) w u
      (fun i => (D i).v (B i) (hpos i)) :=
  ⟨b.program, t.program, (b.prec t hs).program, b.small, t.small, (b.prec t hs).small, hw, hu,
    Columns.Bits.payload_v hD b.program t.program t.small hpos⟩

theorem driver (hK : PField X K) (b : Bounds.Sized X B) (t : Bounds.Sized X d)
    (hs : Small X (fun i => 2^d i)) (hpos : ∀ i, 0 < d i)
    (ha : P X a) (hr : P X r) (hc : P X s) (hD : P X D) (hp : P X pool)
    (hrow : PF X (fun i ε => prefixRow run (E i) (w i) ((D i).v (B i) (hpos i)) (u i)
      (Bounds.precision (B i) (d i)) (pool i)
      (initial (pool i) (hpos i) (a i) (r i) (s i) (D i) (Bounds.precision (B i) (d i)) ε))) :
    P X (fun i => Degree.driver Jet.Input.ordered run (E i) (pool i) (w i) (hpos i)
      (a i) (r i) (s i) (D i) (u i)) := by
  have k := b.prec t hs
  let U := fun i j e => (Family.rows (first (hpos i)) (a i) (r i) (s i) (D i).x
    (Degree.seeds (d i) (pool i)) (Bounds.precision (B i) (d i)) j e).val
  let rows := fun i ε => prefixRow run (E i) (w i) ((D i).v (B i) (hpos i)) (u i)
    (Bounds.precision (B i) (d i)) (pool i)
    (initial (pool i) (hpos i) (a i) (r i) (s i) (D i) (Bounds.precision (B i) (d i)) ε)
  have hU : PF₂ X U := Family.Bits.driverRows hK t.program hp hpos ha hr hc hD k.program k.small
  have he := cached (A := fun i => Col (d i)) (K := K) (U := U) (u := rows)
    (y₀ := fun i => (D i).y) hK (Columns.Bits.indices t.program t.small)
    (branchCount hs) (systemOrder b t hs) (Columns.Bits.payload_y hD) hU hrow
  exact he

end ECSolve.Degree.Bits
