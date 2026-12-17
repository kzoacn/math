import ECSolve.DegreeDriverBits

/-!
# Binary preparation and assembly for the actual rank-two queries

This file isolates the per-sign computation from the input preparation
and final recovery. The presentation, prepared columns and scan list are
all uniform in the encoding family.
-/

namespace ECSolve.Degree.Bits

open TraceCRT.BinaryPT ECIdentity ECIdentity.Digits ECSolve.QuotientLinear
open scoped ECSolve.Columns.Bits

variable {I : Type} {X : I → Tree} {F : I → Primary.Presentation}
    {C : ∀ i, Chart.Input (F i).K} {B d m N : I → ℕ} {u : I → Fin 2 → ℤ}

def nodes (F : Primary.Presentation) (B d : ℕ) := F.pool (Bounds.poolSize B d)

theorem nodes_program (hF : P X F) (hB : Bounds.Sized X B) (hd : Bounds.Sized X d)
    (hs : Small X (fun i => 2^d i)) :
    P X (fun i => nodes (F i) (B i) (d i)) :=
  let h := hB.pool hd hs
  Primary.Presentation.pool_program hF h.program h.small

def requested (F : Primary.Presentation) (C : Chart.Input F.K) (B : ℕ) {d m N : ℕ}
    (hd : 0 < d) (hsize : m < B^d) (u : Fin 2 → ℤ) (hl : N < B^d) (ε : Signs d) :=
  let D := Columns.prepare C B hd u
  let pool := nodes F B d
  let t := Bounds.precision B d
  prefixRow Gauss.solve (Scalar.encoding F) (digits B d m hsize) (D.v B hd)
    (digits B d N hl) t pool (initial pool hd C.a C.r C.s D t ε)

theorem prefixValue_of_rows (hF : P X F) (hC : P X (fun i => Columns.Bits.source (C i)))
    (hB : Bounds.Sized X B) (hd : Bounds.Sized X d)
    (hs : Small X (fun i => (d i + 1)^(d i + 1))) (hpos : ∀ i, 0 < d i)
    (hsize : ∀ i, m i < B i ^ d i) (hu : P X (fun i => (u i 1,u i 0)))
    (hlim : ∀ i, N i < B i ^ d i)
    (hrows : PF X (fun i => requested (F i) (C i) (B i) (hpos i) (hsize i) (u i) (hlim i))) :
    P X (fun i => Degree.prefixValue (F i) (C i) (B i) (hpos i) (hsize i) (u i) (N i)) := by
  have hK := Primary.InputBits.field hF
  have hc := cube hpos hs
  have hp := nodes_program hF hB hd hc
  have hD := Columns.Bits.prepare (C := C) (u := u) hK hC hB.program hd.program hd.small hpos hu
  have he := driver (w := fun i => digits (B i) (d i) (m i) (hsize i))
    (u := fun i => digits (B i) (d i) (N i) (hlim i))
    (E := fun i => Scalar.encoding (F i)) (run := Gauss.solve)
    (a := fun i => (C i).a) (r := fun i => (C i).r) (s := fun i => (C i).s)
    hK hB hd hc hpos hC.fst hC.snd.fst hC.snd.snd.fst hD hp hrows
  refine he.congr fun i => ?_
  rw [Degree.prefixValue, prefixWith, dif_pos (hlim i)]
  rfl

end ECSolve.Degree.Bits
