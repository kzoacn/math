import ECSolve.GaussCell
import ECSolve.IntegralBits

/-!
# Bit lengths for the computed transport, search inputs and quadrature

The height lemmas apply to the actual rational state obtained by
replaying the path. The search bounds apply at all internal nodes.
Every retained site shares the same precision and bit-length exponents.
-/

namespace ECSolve.Gauss.Job
open BinaryEC BinaryEC.ThetaBox BinaryEC.ThetaPoisson BinaryEC.Poisson Matrix
open BinaryEC.Smoothing (Plan Indices spacing rectangles)
open BinaryEC.Enumeration (IntData)

variable {d p B : ℕ} {J : Job d} {R : Measured}
  {c : J.Plans} {D : J.Final c} {h : J.Valid p B} {u : Run D}

theorem Matches.shared (hm : Matches h R u) :
    Shared D.T (periodBits (Fintype.card (Ax d)) J.P J.I) := by
  rw [hm.table]
  exact hm.finished.good.bounds.2

theorem Matches.samples (hm : Matches h R u) {v : Indices (Ax d)} (hv : v ∈ rectangles J.P c)
    {x : Input (Ax d)} (hx : Sample x) :
    let r := Fintype.card (Ax d)
    let z := u.states J.a (lift J.l) (spacing J.P r) v x
    StateGrid (stateDen J.P J.m J.m) z ∧ StateBound ((2:ℝ)^(stateBits r J.P J.I)) z := by
  let r := Fintype.card (Ax d)
  obtain ⟨hg,hb⟩ := initial_samples h.budget h.pos h.sides h.small hv hx
  have ht := path_control hm.finished.good.path
  obtain ⟨hg',hb'⟩ := ht _ _ _ (stateDen_even _ _ _) hg hb
  have hj : (J.trace R c).1.path.length ≤ 12*J.P+2 := by
    have hk : (J.trace R c).1.poles.length ≤ 4*J.P := hm.finished.good.bounds.1
    rw [hm.finished.good.length,moves]
    omega
  have hs := ((gain_fits r (Fits.pow_two (operandBits r J.P J.I))).pow
    (J.trace R c).1.path.length).mono (Nat.mul_le_mul_left _ hj)
  dsimp only
  rw [Run.states,hm.transform]
  exact ⟨hg',hb'.mono ((start_fits r J.P J.I).mul hs).2⟩

def branchSize (J : Job d) :=
  IntData.inputHeight (Fintype.card (Ax d)) (searchBits (Fintype.card (Ax d)) J.P J.I)

def integralSize (J : Job d) :=
  ECSolve.Integral.evalBits (Fintype.card (Ax d × Bool)) J.P
    (exponentBits (Fintype.card (Ax d)) J.P J.I)

theorem Matches.search_heights (hm : Matches h R u)
    {v : Indices (Ax d)} (hv : v ∈ rectangles J.P c) :
    let t := (J.trace R c).1
    let x := J.point t c v 0
    let r := Fintype.card (Ax d)
    IntData.inputBound (reorder (Table.imag t.table)) (x.a ∘ order d) (radius J.P)
      (searchBits r J.P J.I) ∧
      (searchData t.table x J.P).SmallBranches J.branchSize := by
  have hs := hm.samples hv Sample.zero
  have he := hm.states v 0
  rw [liftSample_zero] at he
  dsimp only at hs
  rw [← he] at hs
  exact search_sizes (hm.report v) h.budget hm.finished.good.bounds.2 hs.1 hs.2
    h.small.denom_pos h.small.denom_size

theorem Matches.integral_heights (hm : Matches h R u)
    {v : Indices (Ax d)} (hv : v ∈ rectangles J.P c) (y : Ax d → ℤ)
    (hy : y ∈ (J.probes (J.trace R c).1 c v).1) :
    ECSolve.Integral.PairBits (J.integral (J.trace R c).1 c v y) J.integralSize := by
  have hr := u.region J.a h.symm h.pos h.linear h.budget hv
  have hn := hr.retained ((hm.cover v y).mp hy)
  have ht : Grid 1 (spacing J.P (Fintype.card (Ax d))) := Grid.natural _ _
  have hm' := h.small.denom_pos
  obtain ⟨D',hd,hD,hg⟩ := site_grid hm.shared (stateDen_pos _ hm' hm')
    (stateDen_le h.budget h.small.denom_size) (fun x hx => (hm.samples hv hx).1) ht c v
  exact ECSolve.Integral.eval_size (hm.exponent v y) (hr.form y) hd hD (hg y)
    (fun x hx => (hn x hx).2)

def angleSize (J : Job d) :=
  J.I + angleBits (stateDenBits J.P J.I) (periodBits (Fintype.card (Ax d)) J.P J.I)

theorem Matches.phase_heights (hm : Matches h R u)
    {v : Indices (Ax d)} (hv : v ∈ rectangles J.P c) (y : Ax d → ℤ)
    (hoff : Grid J.m (J.off:ℝ)) :
    let t := (J.trace R c).1
    FractionBits (phaseFraction (J.off + QPoint.angleAt t.table (J.point t c v 0) y))
      J.angleSize := by
  have hp := h.small.denom_pos
  have hs := (hm.samples hv Sample.zero).1
  obtain ⟨e,he,hE,hg⟩ := hs.reference_angle (stateDen_pos _ hp hp)
    (stateDen_le h.budget h.small.denom_size) hm.shared
  have hD : J.m*e ≤ 2^J.angleSize := by
    rw [angleSize,pow_add]
    exact Nat.mul_le_mul h.small.denom_size hE
  apply phaseFraction_size (Nat.mul_pos hp he) hD
  rw [Rat.cast_add,QPoint.angle_val,hm.states,liftSample_zero,← hm.table]
  exact (hoff.enlarge (dvd_mul_right _ e)).add ((hg y).enlarge (dvd_mul_left _ J.m))

theorem Matches.coeff_heights (hm : Matches h R u)
    {v : Indices (Ax d)} (hv : v ∈ rectangles J.P c) (y : Ax d → ℤ)
    (hoff : Grid J.m (J.off:ℝ)) :
    let r := Fintype.card (Ax d)
    let q := allowance J.P J.costHeight r
    let H := factorBits q J.costHeight J.angleSize * (1+r+1+4*J.P)
    let z := J.coeff (J.trace R c).1 c v y
    |z.re| ≤ (2:ℤ)^(J.P+H+4) ∧ |z.im| ≤ (2:ℤ)^(J.P+H+4) := by
  let r := Fintype.card (Ax d)
  let q := allowance J.P J.costHeight r
  let t := (J.trace R c).1
  have ht := (amplitude_le h.budget c).trans
    (pow_le_pow_right₀ (by norm_num) (show J.P ≤ J.costHeight from Nat.le_add_right _ _))
  have hz : ∀ z ∈ t.poles, PoleBits J.costHeight z := fun z hmem =>
    (hm.finished.good.poles z hmem).mono (Nat.le_add_left _ _)
  have hb := product_bound (k:=activeCount c) ht (hm.phase_heights hv y hoff).2 hz q
  have hlen : 1+activeCount c+1+t.poles.length ≤ 1+r+1+4*J.P :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (activeCount_le c) 1) 1)
      hm.finished.good.bounds.1
  dsimp only [coeff,factor]
  rw [Cq.factor_eq]
  exact (hb.size.mono (Nat.mul_le_mul_left _ hlen)).factorCode_bound J.P

end ECSolve.Gauss.Job
