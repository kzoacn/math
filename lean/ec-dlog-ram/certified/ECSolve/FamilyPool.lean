import ECSolve.FamilyBitsSeeds
import ECSolve.ColumnsBitsOrder
import ECSolve.Pool

/-!
# Choosing the seeds directly from an explicit field presentation

Use the first 6d+2 power-basis vectors and assign the retained entries
in digit-column order. This needs neither a generator nor any test of
multiplicative order.
-/

namespace ECSolve.Family

open Primary TraceCRT.BinaryPT ECIdentity.Digits

section Columns

variable {K : Type} [Field K] [DecidableEq K] {d : ℕ}

def columnSeeds (d : ℕ) (pool : List K) : Col d → K :=
  assign (Sieve.scan pool).val Columns.slot

theorem columnSeeds_ok (hd : 0 < d) (pool : List K) (hn : pool.Nodup)
    (hl : 6*d+2 ≤ pool.length) : Chart.Seeds (columnSeeds d pool) (first hd) := by
  apply scan_seeds _ _ hn Columns.slot Columns.slot_injective
  intro i
  have := Columns.slot_lt i
  omega

end Columns

def explicitSeeds (B : Presentation) (d : ℕ) : Col d → B.K :=
  columnSeeds d (B.pool (6*d+2))

theorem explicitSeeds_ok (B : Presentation) {d : ℕ} (hd : 0 < d) (hq : 6*d+2 ≤ B.q) :
    Chart.Seeds (explicitSeeds B d) (first hd) :=
  columnSeeds_ok hd _ (B.pool_distinct hq) (B.pool_length _).ge

namespace Bits

variable {I : Type} {X : I → Tree} {d : I → ℕ}

theorem column_seeds {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]
    [∀ i, DecidableEq (K i)] {pool : ∀ i, List (K i)}
    (hK : PField X K) (hd : P X d) (hp : P X pool) :
    PF X (fun i => columnSeeds (d i) (pool i)) :=
  assign_seeds (A := fun i => Col (d i)) (slot := fun i => Columns.slot (d := d i))
    hK hp (Columns.Bits.slotFn hd)

theorem explicit_seeds {B : I → Presentation}
    (hB : P X B) (hd : P X d) (hs : Small X d) :
    PF X (fun i => explicitSeeds (B i) (d i)) :=
  column_seeds (InputBits.field hB) hd (Presentation.pool_program hB
    (((P.const X 6).nmul hd).nadd (P.const X 2))
    (((Small.const X 6).mul hs).add (Small.const X 2)))

end Bits
end ECSolve.Family
