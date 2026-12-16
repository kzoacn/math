import ECSolve.TightDegreeValue
import ECSolve.DegreeValueBits
import ECSolve.NormalizeParams

/-!
# Uniform bit program for quartic precision

The number of branches and the precision fit the same smallness
hypotheses as the original prefix program. The matrix, interpolation
and slot construction all use the new row length.
-/

namespace ECSolve.TightDegree.Bits

open TraceCRT.BinaryPT ECIdentity ECIdentity.Digits ECSolve.QuotientLinear
open ECIdentity.Reassembly (Encoding)
open scoped ECSolve.Columns.Bits ECSolve.Degree

variable {I : Type} {X : I → Tree} {B d : I → ℕ}

private theorem base_eq (d : ℕ) : base d = Degree.netBudget 0 d / 8 := by
  simp only [Degree.netBudget, QuotientHalve.budget, Degree.radius, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_add, one_pow, mul_one, Nat.mul_div_cancel _ (by decide : 0 < 8)]
  rfl

theorem base_sized (hd : Bounds.Sized X d) (hs : Small X (fun i => 2^d i)) :
    Bounds.Sized X (fun i => base (d i)) := by
  have h := (Bounds.Sized.c X 0).cutoff hd hs
  refine ⟨(h.program.ndiv (P.const X 8)).congr fun i => (base_eq _).symm, h.small.mono ?_⟩
  intro i
  rw [base_eq]
  exact Nat.div_le_self _ _

theorem order_sized (hB : Bounds.Sized X B) (hd : Bounds.Sized X d)
    (hs : Small X (fun i => 2^d i)) :
    Bounds.Sized X (fun i => order (B i) (d i)) := by
  have hc := ((Bounds.Sized.c X 100).times (hd.next.pow 3)).next
  have hp := ((Bounds.Sized.c X 8).times (hc.pow 2)).times (hB.pow 4)
  exact (base_sized hd hs).next.times (((Bounds.Sized.c X 5).times hd).times hp)

theorem precision_sized (hB : Bounds.Sized X B) (hd : Bounds.Sized X d)
    (hs : Small X (fun i => 2^d i)) :
    Bounds.Sized X (fun i => precision (B i) (d i)) :=
  (Bounds.Sized.c X 2).times (order_sized hB hd hs)

theorem pool (hB : Bounds.Sized X B) (hd : Bounds.Sized X d)
    (hs : Small X (fun i => 2^d i)) :
    Bounds.Sized X (fun i => poolSize (B i) (d i)) :=
  (hB.scan hd (precision_sized hB hd hs)).top
    (((Bounds.Sized.c X 2).times hd.cols).plus (Bounds.Sized.c X 4))

section Driver
variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]
    {a r s : ∀ i, K i} {D : ∀ i, Columns.Payload (K i) (d i)}
    {w u : ∀ i, Word (B i) (d i)} {pool : ∀ i, List (K i)}
    {E : ∀ i, Encoding (K i)} {run : Scalar.Solver}

theorem driver (hsolver : Scalar.PolynomialSolver run) (hE : Scalar.PEncoding X E)
    (hB : Bounds.Sized X B) (hd : Bounds.Sized X d)
    (hs : Small X (fun i => (d i+1)^(d i+1))) (hpos : ∀ i, 0 < d i)
    (hw : PF X w) (hu : PF X u) (ha : P X a) (hr : P X r) (hc : P X s)
    (hD : P X D) (hp : P X pool) :
    P X (fun i => TightDegree.driver run (E i) (pool i) (w i) (hpos i)
      (a i) (r i) (s i) (D i) (u i)) := by
  have h₂ := Degree.Bits.cube hpos hs
  let k := fun i => precision (B i) (d i)
  have hk : Bounds.Sized X k := precision_sized hB hd h₂
  let U := fun i j b => (Family.rows (first (hpos i)) (a i) (r i) (s i) (D i).x
    (Degree.seeds (d i) (pool i)) (k i) j b).val
  let rows := fun i ε => Degree.prefixRow run (E i) (w i) ((D i).v (B i) (hpos i)) (u i)
    (k i) (pool i) (Degree.Bits.initial (pool i) (hpos i) (a i) (r i) (s i) (D i) (k i) ε)
  have hU : PF₂ X U := Family.Bits.driverRows hE.field hd.program hp hpos ha hr hc hD
    hk.program hk.small
  have hi : Expand.Bits.Input X k w u (fun i => (D i).v (B i) (hpos i)) :=
    ⟨hB.program, hd.program, hk.program, hB.small, hd.small, hk.small, hw, hu,
      Columns.Bits.payload_v hD hB.program hd.program hd.small hpos⟩
  have hrows : PF X rows := by
    intro J Y σ f ε he
    exact Degree.Bits.row_program (Degree.Bits.rowPrograms hsolver) hE hpos hi hs hp
      ha hr hc hD f he
  have h := Degree.Bits.cached (A := fun i => Col (d i)) (K := K) (U := U) (u := rows)
    (y₀ := fun i => (D i).y) hE.field (Columns.Bits.indices hd.program hd.small)
    (Degree.Bits.branchCount h₂) (order_sized hB hd h₂) (Columns.Bits.payload_y hD) hU hrows
  exact h

end Driver

variable {F : I → Primary.Presentation} {C : ∀ i, Chart.Input (F i).K}
    {m N : I → ℕ} {u : I → Fin 2 → ℤ}

theorem tightPrefixValue (hsolver : Scalar.PolynomialSolver Gauss.solve)
    (hF : P X F) (hC : P X (fun i => Columns.Bits.source (C i)))
    (hB : Bounds.Sized X B) (hd : Bounds.Sized X d)
    (hs : Small X (fun i => (d i+1)^(d i+1))) (hpos : ∀ i, 0 < d i)
    (hm : P X m) (hsize : ∀ i, m i < B i ^ d i)
    (hu : P X (fun i => (u i 1,u i 0))) (hN : P X N) (hlim : ∀ i, N i < B i ^ d i) :
    P X (fun i => TightDegree.tightPrefixValue (F i) (C i) (B i) (hpos i) (hsize i)
      (u i) (N i)) := by
  have hK := Primary.InputBits.field hF
  have hD := Columns.Bits.prepare (C := C) (u := u) hK hC hB.program hd.program hd.small hpos hu
  have hn := pool hB hd (Degree.Bits.cube hpos hs)
  have hp := Primary.Presentation.pool_program hF hn.program hn.small
  have he := driver (w := fun i => digits (B i) (d i) (m i) (hsize i))
    (u := fun i => digits (B i) (d i) (N i) (hlim i))
    (a := fun i => (C i).a) (r := fun i => (C i).r) (s := fun i => (C i).s)
    hsolver (Scalar.encoding_bits hF) hB hd hs hpos (Columns.Bits.digits hB.program hd.small hm hsize)
    (Columns.Bits.digits hB.program hd.small hN hlim) hC.fst hC.snd.fst hC.snd.snd.fst hD hp
  refine he.congr fun i => ?_
  rw [TightDegree.tightPrefixValue, dif_pos (hlim i)]

theorem prefixCost (hsolver : Scalar.PolynomialSolver Gauss.solve) :
    Normalize.Bits.PrefixCost TightDegree.tightPrefixValue where
  program := by
    intro I X F C B d m N u hF hC hB hd hs hpos hm hsize hu hN hlim
    exact tightPrefixValue (C := C) (u := u) hsolver hF hC hB hd hs hpos hm hsize hu hN hlim

end ECSolve.TightDegree.Bits
