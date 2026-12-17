import ECSolve.FamilyInput
import ECSolve.PrimaryField
import ECSolve.QuotientLinearPack

/-!
# Uniform binary programs for the common lines and the two initial roots

All inputs are field scalars or indexed field lookups. Reading a branch
parameter only requires a single sign bit and comparison with the anchor.
-/

namespace ECSolve.Family

open TraceCRT.BinaryPT QuotientLinear

def destination {A K : Type*} [DecidableEq A] [Zero K] (o : A) (y : A → K) (j : A) : K :=
  if j = o then 0 else y j

namespace Bits
variable {I : Type} {X : I → Tree} {K : I → Type} [∀ i, Field (K i)] [∀ i, Pack (K i)]

section Scalars
variable {u z : ∀ i, K i} (hK : PField X K)
include hK

theorem initial (hu : P X u) (j : ℕ) : P X (fun i => Chart.initial (u i) j) :=
  hK.div (hK.mul (hK.pow hu (P.const X (Chart.choose j)))
    (hK.sub hK.one (hK.pow hu (P.const X j))))
    (hK.pow (hK.sub hK.one hu) (P.const X (j^2)))

theorem anchorA (hu : P X u) : P X (fun i => Chart.a₀ (u i)) := initial hK hu 2

theorem anchorS (hu : P X u) : P X (fun i => Chart.s₀ (u i)) :=
  hK.div (initial hK hu 3) (hK.pow (anchorA hK hu) (P.const X 2))

theorem anchorR (hu : P X u) : P X (fun i => Chart.r₀ (u i)) :=
  hK.div (hK.add (initial hK hu 4) (hK.pow (anchorA hK hu) (P.const X 5)))
    (hK.mul (hK.pow (anchorA hK hu) (P.const X 2)) (initial hK hu 3))

theorem abscissa (hz : P X z) : P X (fun i => ECIdentity.NodalDet.nodalX (z i)) :=
  hK.div hz (hK.pow (hK.sub hK.one hz) (P.const X 2))

theorem start_plus (hu : P X u) (hz : P X z) :
    P X (fun i => nodalPlus (u i) (z i)) :=
  hK.div (hK.mul (hK.mul hu (hK.sub hK.one hz))
    (hK.sub hK.one (hK.mul hz (hK.pow hu (P.const X 2)))))
    (hK.mul (hK.pow (hK.sub hK.one hu) (P.const X 2))
      (hK.pow (hK.sub hK.one (hK.mul hz hu)) (P.const X 2)))

theorem start_ordinate (hu : P X u) (hz : P X z) :
    P X (fun i => nodalOrd (u i) (z i)) :=
  hK.div (hK.mul (start_plus hK hu hz)
    (hK.pow (hK.sub (abscissa hK hz) (abscissa hK hu)) (P.const X 2))) (anchorA hK hu)

theorem line (hu : P X u) (hz : P X z) : P X (fun i => lineList (u i) (z i)) :=
  hu.cons (hK.sub hz hu).singleton

end Scalars

variable {A : I → Type} [∀ i, Pack (A i)] {o : ∀ i, A i}
  {a r s : ∀ i, K i} {x y z : ∀ i, A i → K i}

theorem input_a (hK : PField X K) (ho : P X o) (ha : P X a) (hz : PF X z) :
    P X (fun i => (input (o i) (a i) (r i) (s i) (x i) (z i)).a) :=
  line hK (anchorA hK (hz.apply ho)) ha

theorem input_r (hK : PField X K) (ho : P X o) (hr : P X r) (hz : PF X z) :
    P X (fun i => (input (o i) (a i) (r i) (s i) (x i) (z i)).r) :=
  line hK (anchorR hK (hz.apply ho)) hr

theorem input_s (hK : PField X K) (ho : P X o) (hs : P X s) (hz : PF X z) :
    P X (fun i => (input (o i) (a i) (r i) (s i) (x i) (z i)).s) :=
  line hK (anchorS hK (hz.apply ho)) hs

theorem input_x (hK : PField X K) (ho : P X o) (hx : PF X x) (hz : PF X z) :
    PF X (fun i => (input (o i) (a i) (r i) (s i) (x i) (z i)).ξ) := by
  intro J Y σ h j hj
  have hf := hK.pull h
  exact line hf (hf.sub (abscissa hf (hz h hj)) ((abscissa hK (hz.apply ho)).pull h)) (hx h hj)

variable [∀ i, DecidableEq (A i)] [∀ i, FaithfulPack (A i)]

theorem destination_y (hK : PField X K) (ho : P X o) (hy : PF X y) :
    PF X (fun i => destination (o i) (y i)) := by
  intro J Y σ h j hj
  exact (hj.eq (ho.pull h)).ite (hK.zero.pull h) (hy h hj)

theorem signs {ε : ∀ i, A i → Bool} (hK : PField X K) (ho : P X o)
    (hz : PF X z) (hε : PF X ε) :
    PF X (fun i => Family.signs (o i) (z i) (ε i)) := by
  intro J Y σ h j hj
  have ht := hz h hj
  exact (hj.eq (ho.pull h)).ite ht ((hε h hj).bite ht ((hK.pull h).inv ht))

theorem all_signs [∀ i, LayoutOrder (A i)]
    (hK : PField X K) (ho : P X o) (hz : PF X z) :
    PF₂ X (fun i => Family.signs (o i) (z i)) := by
  intro J Y σ h ε j hε hj
  have ht := hz h hj
  exact (hj.eq (ho.pull h)).ite ht ((hε.branchApply hj).bite ht ((hK.pull h).inv ht))

end Bits
end ECSolve.Family
