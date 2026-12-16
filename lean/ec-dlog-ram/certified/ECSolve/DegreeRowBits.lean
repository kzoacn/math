import ECSolve.DegreePrepareBits

/-!
# Composing the binary programs for one branch

The two operations needed here are reading one slot of the supplied
chart and interpolation of one prefix. The latter is applied to each
sign vector by the materialization step.
-/

namespace ECSolve.Degree.Bits

open TraceCRT.BinaryPT ECIdentity ECIdentity.Digits ECSolve.QuotientLinear
open ECIdentity.Reassembly (Encoding)
open scoped ECSolve.Columns.Bits

/-- Program specifications for the two operations inside a branch. -/
structure RowPrograms (run : Scalar.Solver) : Prop where
  ordered : ∀ {I : Type} {X : I → Tree} {K : I → Type}
      [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]
      {d k : I → ℕ} {A : ∀ i, Jet.Input (Col (d i)) (K i)}
      {o : ∀ i, Col (d i)} {z : ∀ i, Col (d i) → K i} {c : ∀ i, Edge.Label (d i) → K i},
    Jet.PI X A → PField X K → P X d → P X k → Small X k → P X o → PF X z → PF X c →
      PF X (fun i j => ((A i).ordered (z i) (o i) (c i) (k i) j).val)
  interpolate : ∀ {I : Type} {X : I → Tree} {K : I → Type}
      [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]
      {B d k : I → ℕ} {w u : ∀ i, Word (B i) (d i)} {v : ∀ i, Pullback.Forms (B i) (d i)}
      {E : ∀ i, Encoding (K i)} {pool : ∀ i, List (K i)}
      {init : ∀ i, Expand.EdgeSlot (d i) → TraceRead.Run (List (K i))},
    Expand.Bits.Input X k w u v → Scalar.PEncoding X E →
      Small X (fun i => (d i+1)^(d i+1)) → P X pool → PF X (fun i j => (init i j).val) →
      P X (fun i => prefixRow run (E i) (w i) (v i) (u i) (k i) (pool i) (init i))

variable {I : Type} {X : I → Tree} {K : I → Type}
    [∀ i, Field (K i)] [∀ i, Pack (K i)] [∀ i, DecidableEq (K i)]
    {B d k : I → ℕ} {run : Scalar.Solver}
    {a r s : ∀ i, K i} {D : ∀ i, Columns.Payload (K i) (d i)}
    {w u : ∀ i, Word (B i) (d i)} {pool : ∀ i, List (K i)} {E : ∀ i, Encoding (K i)}

theorem initial_eq {L : Type} [Field L] [DecidableEq L] {n : ℕ}
    (pool : List L) (hd : 0 < n) (a r s : L) (D : Columns.Payload L n)
    (k : ℕ) (ε : Signs n) :
    initial pool hd a r s D k ε =
      (Family.input (first hd) a r s D.x (Degree.seeds n pool)).ordered
        (Family.signs (first hd) (Degree.seeds n pool) ε) (first hd)
        (fun j => (D.c j).val) k := rfl

omit [∀ i, DecidableEq (K i)] in
theorem units (hD : P X D) : PF X (fun i j => ((D i).c j).val) := by
  intro J Y σ h j hj
  exact (Columns.Bits.payload_c hD h hj).of_encode fun _ => rfl

theorem initial_program (p : RowPrograms run) (hK : PField X K)
    (hd : P X d) (hk : P X k) (sk : Small X k) (hpos : ∀ i, 0 < d i)
    (ha : P X a) (hr : P X r) (hs : P X s) (hD : P X D) (hp : P X pool)
    {ε : ∀ i, Signs (d i)} (he : P X ε) :
    PF X (fun i j =>
      (initial (pool i) (hpos i) (a i) (r i) (s i) (D i) (k i) (ε i) j).val) := by
  have hJ := Family.Bits.driverInput hK hd hp hpos ha hr hs hD
  have hU : PF X (fun i => Family.signs (first (hpos i)) (Degree.seeds (d i) (pool i)) (ε i)) :=
    Family.Bits.driverSignsAt hK hd hp hpos he
  simp only [initial_eq]
  exact @RowPrograms.ordered run p I X K _ _ _ d k _ _ _ _ hJ hK hd hk sk
    (Columns.Bits.first_col hpos) hU (units hD)

theorem row_program (p : RowPrograms run) (hE : Scalar.PEncoding X E)
    (hpos : ∀ i, 0 < d i)
    (hx : Expand.Bits.Input X k w u (fun i => (D i).v (B i) (hpos i)))
    (hb : Small X (fun i => (d i+1)^(d i+1))) (hp : P X pool)
    (ha : P X a) (hr : P X r) (hs : P X s) (hD : P X D) :
    PF X (fun i ε => prefixRow run (E i) (w i) ((D i).v (B i) (hpos i)) (u i) (k i)
      (pool i) (initial (pool i) (hpos i) (a i) (r i) (s i) (D i) (k i) ε)) := by
  intro J Y σ h ε he
  refine p.interpolate (hx.pull h) (hE.pull h) (hb.pull h) (hp.pull h) ?_
  exact initial_program p (hE.field.pull h) (hx.pd.pull h) (hx.pK.pull h)
    (hx.sK.pull h) (fun j => hpos (σ j)) (ha.pull h) (hr.pull h) (hs.pull h)
    (hD.pull h) (hp.pull h) he

section Actual
variable {F : I → Primary.Presentation} {C : ∀ i, Chart.Input (F i).K}
    {m N : I → ℕ} {off : I → Fin 2 → ℤ}

theorem prefix_of_programs (p : RowPrograms Gauss.solve)
    (hF : P X F) (hC : P X (fun i => Columns.Bits.source (C i)))
    (hB : Bounds.Sized X B) (hd : Bounds.Sized X d)
    (hs : Small X (fun i => (d i+1)^(d i+1))) (hpos : ∀ i, 0 < d i)
    (hm : P X m) (hsize : ∀ i, m i < B i ^ d i)
    (hu : P X (fun i => (off i 1,off i 0))) (hN : P X N) (hlim : ∀ i, N i < B i ^ d i) :
    P X (fun i => Degree.prefixValue (F i) (C i) (B i) (hpos i) (hsize i) (off i) (N i)) := by
  refine prefixValue_of_rows (C := C) (u := off) hF hC hB hd hs hpos hsize hu hlim ?_
  have hK := Primary.InputBits.field hF
  have hD := Columns.Bits.prepare (C := C) (u := off) hK hC hB.program hd.program hd.small hpos hu
  have hc := cube hpos hs
  have hi := input (w := fun i => digits (B i) (d i) (m i) (hsize i))
    (u := fun i => digits (B i) (d i) (N i) (hlim i))
    hB hd hc hpos (Columns.Bits.digits hB.program hd.small hm hsize)
    (Columns.Bits.digits hB.program hd.small hN hlim) hD
  intro J Y σ g ε he
  exact row_program p (Scalar.encoding_bits hF) hpos hi hs (nodes_program hF hB hd hc)
    hC.fst hC.snd.fst hC.snd.snd.fst hD g he

end Actual
end ECSolve.Degree.Bits
