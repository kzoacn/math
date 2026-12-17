import ECSolve.FamilyBitsInput
import ECSolve.FamilyBitsNewton

/-!
# Uniform bit computation of all path inputs and requested ordinate rows

The lookup routines for the columns remain parameters. In particular,
the proof for a requested ordinate does not require enumerating the full
set of branches.
-/

namespace ECSolve.Family.Bits

open TraceCRT.BinaryPT Jet

variable {I : Type} {X : I → Tree} {K : I → Type}
    [∀ i, Field (K i)] [∀ i, Pack (K i)] {k : I → ℕ}
    {a r s : ∀ i, K i} {A : I → Type} [∀ i, Pack (A i)] {o : ∀ i, A i}

theorem path {x z : ∀ i, A i → K i}
    (hK : PField X K) (ho : P X o) (ha : P X a) (hr : P X r) (hs : P X s)
    (hx : PF X x) (hz : PF X z) :
    PI X (fun i => input (o i) (a i) (r i) (s i) (x i) (z i)) where
  a := input_a hK ho ha hz
  r := input_r hK ho hr hz
  s := input_s hK ho hs hz
  ξ := input_x hK ho hx hz

theorem ordinary {x u z : ∀ i, K i} {b : I → Bool}
    (hK : PField X K) (hk : P X k) (sk : Small X k) (ha : P X a) (hr : P X r)
    (hs : P X s) (hx : P X x) (hu : P X u) (hz : P X z) (hb : P X b) :
    PC X (fun i => Family.ordinary (a i) (r i) (s i) (x i) (u i) (z i) (k i) (b i)) := by
  have ht := PC.load hk (line hK (hK.sub (abscissa hK hz) (abscissa hK hu)) hx)
  have hA := PC.load hk (line hK (anchorA hK hu) ha)
  have hR := PC.load hk (line hK (anchorR hK hu) hr)
  have hS := PC.load hk (line hK (anchorS hK hu) hs)
  have hl := (hR.mul hK hk ht).add hK hA
  have h₂ := ht.pow hK hk sk (P.const X 2) (Small.const X 2)
  have h₃ := ht.pow hK hk sk (P.const X 3) (Small.const X 3)
  have hn := h₃.add hK (hS.mul hK hk h₂)
  have hy := start_ordinate hK hu (hb.bite hz (hK.inv hz))
  simp only [Family.ordinary]
  exact (solve hK hk sk hl hn hy).charge (fun _ => 1024)

theorem rows [∀ i, DecidableEq (A i)] [∀ i, FaithfulPack (A i)]
    {x z : ∀ i, A i → K i} (hK : PField X K) (ho : P X o)
    (ha : P X a) (hr : P X r) (hs : P X s) (hx : PF X x) (hz : PF X z)
    (hk : P X k) (sk : Small X k) :
    PF₂ X (fun i j b => (Family.rows (o i) (a i) (r i) (s i) (x i) (z i) (k i) j b).val) := by
  intro J Y σ h j b hj hb
  have hf := hK.pull h
  have hu := (hz.apply ho).pull h
  have hy := ordinary hf (hk.pull h) (sk.pull h) (ha.pull h) (hr.pull h) (hs.pull h)
    (hx h hj) hu (hz h hj) hb
  refine ((hj.eq (ho.pull h)).ite (hb.bite hf.one hf.zero).singleton hy.val).congr ?_
  intro i
  dsimp only [Family.rows]
  split <;> rfl

end ECSolve.Family.Bits
