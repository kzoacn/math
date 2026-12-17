import ECSolve.FamilyPool
import ECSolve.FamilyBitsRows
import ECSolve.DegreeDriver
import ECSolve.DegreeLayout
import ECSolve.ColumnsBitsPrepare

/-!
# Uniform path preparation in the prefix driver

A single pool supplies both the interpolation nodes and the marked
columns. Seed extraction reads its prescribed prefix only. The common
lines, the selected multiplicative parameters and the two ordinate
rows are then available directly from the prepared column tables.
-/

namespace ECSolve.Family.Bits

open TraceCRT.BinaryPT ECIdentity.Digits ECSolve.QuotientLinear ECSolve.Degree
open scoped ECSolve.Columns.Bits

variable {I : Type} {X : I → Tree} {K : I → Type}
    [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]
    {d k : I → ℕ} {pool : ∀ i, List (K i)}

theorem driverSeeds (hK : PField X K) (hd : P X d) (hp : P X pool) :
    PF X (fun i => Degree.seeds (d i) (pool i)) := by
  have ht := ((P.const X 2).nmul (((P.const X 3).nmul hd).nsub (P.const X 1))).nadd
    (P.const X 4)
  intro J Y σ h j hj
  exact column_seeds hK hd (hp.take ht) h hj

variable {a r s : ∀ i, K i} {D : ∀ i, Columns.Payload (K i) (d i)}
    (hK : PField X K) (hd : P X d) (hp : P X pool) (hpos : ∀ i, 0 < d i)

include hK hd hp

theorem driverInput (ha : P X a) (hr : P X r) (hs : P X s) (hD : P X D) :
    Jet.PI X (fun i => input (first (hpos i)) (a i) (r i) (s i)
      (D i).x (Degree.seeds (d i) (pool i))) := by
  apply path hK (Columns.Bits.first_col hpos) ha hr hs
  · exact Columns.Bits.payload_x hD
  exact driverSeeds hK hd hp

theorem driverRows (ha : P X a) (hr : P X r) (hs : P X s) (hD : P X D)
    (hk : P X k) (sk : Small X k) :
    PF₂ X (fun i j b => (Family.rows (first (hpos i)) (a i) (r i) (s i)
      (D i).x (Degree.seeds (d i) (pool i)) (k i) j b).val) := by
  intro J Y σ h j b hj hb
  exact rows (x := fun i => (D i).x) (z := fun i => Degree.seeds (d i) (pool i))
    hK (Columns.Bits.first_col hpos) ha hr hs (Columns.Bits.payload_x hD)
    (driverSeeds hK hd hp) hk sk h hj hb

theorem driverSigns :
    PF₂ X (fun i => Family.signs (first (hpos i)) (Degree.seeds (d i) (pool i))) := by
  apply all_signs hK (Columns.Bits.first_col hpos)
  exact driverSeeds hK hd hp

theorem driverSignsAt {ε : ∀ i, Col (d i) → Bool} (he : P X ε) :
    PF X (fun i => Family.signs (first (hpos i)) (Degree.seeds (d i) (pool i)) (ε i)) := by
  intro J Y σ h j hj
  exact driverSigns hK hd hp hpos h (he.pull h) hj

end ECSolve.Family.Bits
