import ECSolve.ExpandPrefix
import ECSolve.ScalarSolve

/-!
# The scalar solver applied to edge requests

Only the explicit exponent values read at points of a box enter the
scalar solver. The global quadratic extension is a certificate for
these finite data. It is never evaluated by the solver.
-/

noncomputable section
namespace ECSolve.Expand

open Finset Polynomial ECIdentity ECIdentity.Digits ECIdentity.ExplicitPowers
open ECIdentity.Reassembly (Encoding)
open ECIdentity.Uniqueness (cut)

attribute [local instance] Pullback.colOrder

variable {L : Type*} {B d K : ℕ} {w : Word B d} {v : Pullback.Forms B d}
    {hd : 0 < d} {h : Col d → ℕ}

def dimension (r : Request w) :=
  d + Edge.ordinaryCount w r.2.1.val + 3 * Edge.quotientCount w r.2.1.val

theorem dimension_le (r : Request w) : dimension r ≤ 8*d-1 := by
  rw [dimension, ← Joint.axes_count]
  exact Edge.dimension r.2.1.isLt

def domain (K : ℕ) (u : Word B d) (r : Request w) :
    Scalar.Domain (Edge.Axis w r.2.1.val) (dimension r) where
  axis := axisEquiv _ _ _
  lo := lo K _ (Edge.multiplier w r.2.1.val) r.2.2 u r.1
  len := len K _ (Edge.multiplier w r.2.1.val) r.2.2 u r.1

theorem domain_box (K : ℕ) (u : Word B d) (r : Request w) :
    (domain K u r).box = Edge.flatBox K w r.2.1.val r.2.2 u r.1 :=
  (box_eq K _ (Edge.multiplier w r.2.1.val) r.2.2 u r.1).symm

def readExponent (v : Pullback.Forms B d) (K : ℕ) (u : Word B d) (r : Request w)
    (i : EdgeSlot d) (z : Edge.Axis w r.2.1.val → ℤ) : ℤ :=
  shiftedE (Edge.multiplier w r.2.1.val) (Edge.ordinaryForm w r.2.1.val v)
    (Edge.quotientForm w r.2.1.val v) (Edge.externalForm w r.2.1.val v 0)
    (fun _ => edgeShift B d K) r.2.2 i (readPoint u z)

theorem readExponent_eq (hv : Edge.RepresentsAll hd h w v) (K : ℕ) (u : Word B d)
    (r : Request w) (i : EdgeSlot d) {z : Edge.Axis w r.2.1.val → ℤ}
    (hz : z ∈ (domain K u r).box) :
    readExponent v K u r i z = (edgeFactors hv r.2.1).exponent (edgeShift B d K) r.2.2 i z := by
  rw [domain_box] at hz
  exact ((edgeFactors hv r.2.1).exponent_read _ _ i u r.1 hz).symm

theorem quadratic (hv : Edge.RepresentsAll hd h w v) (K : ℕ) (u : Word B d)
    (r : Request w) (i : EdgeSlot d) :
    (domain K u r).Quadratic (readExponent v K u r i) := by
  obtain ⟨p,hp,he⟩ := (domain K u r).of_poly
    ((edgeFactors hv r.2.1).exponent_poly (edgeShift B d K) r.2.2 i)
  refine ⟨p,hp,fun z hz => ?_⟩
  rw [readExponent_eq hv K u r i hz, he z hz]

theorem readExponent_bound (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (K : ℕ) (u : Word B d) (r : Request w) {z : Edge.Axis w r.2.1.val → ℤ}
    (hz : z ∈ (domain K u r).box) :
    (∀ i, 0 ≤ readExponent v K u r i z) ∧
      ∑ i, (readExponent v K u r i z).natAbs ≤ edgeDegree B d K := by
  have he := fun i => readExponent_eq hv K u r i hz
  rw [domain_box] at hz
  obtain ⟨hn,hs⟩ := edge_exponent_bound hB hv K u r.1 r.2.1 r.2.2 hz
  simp only [he]
  refine ⟨hn, (sum_le_sum fun i _ => ?_).trans hs⟩
  have := hn i
  omega

variable [Field L]

def phaseReply (run : Scalar.Solver) (E : Encoding L) (v : Pullback.Forms B d)
    (K : ℕ) (u : Word B d) (b : EdgeSlot d → L) (r : Request w) : L :=
  (domain K u r).node run E (edgeDegree B d K) (2*K+B+2) b (readExponent v K u r)

theorem phaseReply_eq {run : Scalar.Solver} (hr : Scalar.Valid run)
    (E : Encoding L) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (K : ℕ) (u : Word B d) (b : EdgeSlot d → L) (hb : ∀ i, b i ≠ 0) (r : Request w) :
    phaseReply run E v K u b r = Flatten.Node (domain K u r).box b
      ((edgeFactors hv r.2.1).exponent (edgeShift B d K) r.2.2) := by
  have hn (z) (hz : z ∈ (domain K u r).box) (i : EdgeSlot d) :
      0 < Scalar.shift 1 (readExponent v K u r) i z := by
    have := (readExponent_bound hB hv K u r hz).1 i
    unfold Scalar.shift
    omega
  have hw (i) : (domain K u r).len i ≤ 2*K+B+2 :=
    edge_length hB K u r.1 r.2.1 r.2.2 i
  refine ((domain K u r).shifted_correct hr E hb (quadratic hv K u r) hn
    (fun z hz => (readExponent_bound hB hv K u r hz).2) hw).trans ?_
  refine sum_congr rfl fun z hz => prod_congr rfl fun i _ => ?_
  rw [← readExponent_eq hv K u r i hz, ← zpow_natCast,
    Int.toNat_of_nonneg ((readExponent_bound hB hv K u r hz).1 i)]

variable [DecidableEq L]

theorem sample_reply {run : Scalar.Solver} (hr : Scalar.Valid run)
    (E : Encoding L) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (U : EdgeSlot d → L[X]) (u : Word B d) (r : Request w) {pool : List L} {x : L}
    (hx : x ∈ samples B K pool U) :
    phaseReply run E v K u (scalar U x) r = edgeQuery hv U K u r x := by
  rw [phaseReply_eq hr E hB hv K u _ (samples_nonzero _ _ _ _ hx), domain_box]
  rfl

/-- This specialization leaves only the phase approximation task and
the calculation of the finite input slots. -/
theorem prefix_from_phases {run : Scalar.Solver} (hr : Scalar.Valid run) (E : Encoding L)
    {z : Col d → L} {o : Col d} (P : Chart.Path z o) (hs : Chart.Seeds z o)
    (c : Edge.Label d → Lˣ) (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (u : Word B d) {pool : List L} (hn : pool.Nodup) (hc : edgeScan B d K ≤ pool.length)
    {U : EdgeSlot d → L[X]} (hU : U = branchSlots P hs c K) :
    cut L K (prefixRead K pool U
      (fun (r : Request w) x => phaseReply run E v K u (scalar U x) r) : PowerSeries L) =
    cut L K (Edge.prefixList (pathValues P hs (liftUnits c)) w v 0 u) :=
  prefix_recovery P hs c hv hn hc hB u hU (fun r _ hx => sample_reply hr E hB hv U u r hx)

end ECSolve.Expand
