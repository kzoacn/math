import ECSolve.ExpandSeries
import ECIdentity.Edge

/-!
# Uniform sizes for an actual digit schedule

Use the original external exponents with no preliminary shift.
The same slot order, shift bound, polynomial degree bound and scan
length apply for every step, prefix digit and branch.
-/

noncomputable section
namespace ECSolve.Expand

open Finset ECIdentity ECIdentity.Digits ECIdentity.ExplicitPowers

attribute [local instance] Pullback.colOrder

variable {B d : ℕ} {w : Word B d} {v : Pullback.Forms B d}
    {hd : 0 < d} {h : Col d → ℕ}

def edgeH (B d : ℕ) := 100*(d+1)^3*B^2

def edgeExternal (B d : ℕ) := 20*d*B^2*(edgeH B d)^2

def edgeShift (B d K : ℕ) := shiftSize B (4*d) d (edgeH B d) (edgeExternal B d) K

def edgeTags (d : ℕ) := 3 + 3*(3*d-1) + 2*(3*d-1)^2

def edgeSlots (d : ℕ) := 1 + 2*edgeTags d

def edgeDegree (B d K : ℕ) := degreeLimit (edgeTags d) (edgeShift B d K)

def edgeNodes (B d K : ℕ) := nodeCount K (edgeDegree B d K)

def edgeScan (B d K : ℕ) := scanCount K (edgeDegree B d K) (edgeSlots d)

abbrev EdgeSlot (d : ℕ) := Slots (Col d) (Edge.labelCount d)

theorem edge_slot_count (d : ℕ) : Fintype.card (EdgeSlot d) = edgeSlots d := by
  rw [Flatten.card_slots, Edge.tag_count]
  rfl

theorem edge_norm {q : Col d → ℤ} (hq : ∑ i, |q i| ≤ Pullback.Hbound B d) :
    ∑ i, (q i).natAbs ≤ edgeH B d := by
  apply Int.ofNat_le.mp
  simpa only [Nat.cast_sum, Int.natCast_natAbs] using
    (show ∑ i, |q i| ≤ (edgeH B d : ℤ) from hq)

theorem edge_external (hv : Edge.RepresentsAll hd h w v) (j : Edge.Step w)
    (i : Fin (Edge.labelCount d)) (z : Word B d) :
    (Edge.externalForm w j.val v 0 i z).natAbs ≤ edgeExternal B d := by
  have hn (a : Edge.Label d) : 0 ≤ Pullback.budget B hd a :=
    (abs_nonneg _).trans (Pullback.total_budget hv z j.isLt a)
  have hq := (Edge.external_bound hv j.isLt i z).trans
    ((single_le_sum (f := Pullback.budget B hd) (fun a _ => hn a)
      (mem_univ (Edge.label d i))).trans (Pullback.budget_sum hd (w ⟨0,hd⟩).pos))
  apply Int.ofNat_le.mp
  simpa only [Int.natCast_natAbs, edgeExternal, edgeH, Pullback.Hbound,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hq

/-- On an actual edge some ordinary slots coincide. They are retained
with multiplicity. -/
def edgeFactors (hv : Edge.RepresentsAll hd h w v) (j : Edge.Step w) :
    Factors (Col d) B d (Edge.ordinaryCount w j.val) (Edge.quotientCount w j.val)
      (Edge.labelCount d) where
  b := Edge.multiplier w j.val
  v := Edge.ordinaryForm w j.val v
  w := Edge.quotientForm w j.val v
  Q := Edge.externalForm w j.val v 0
  hv := Edge.ordinary_affine hv _
  hw := Edge.quotient_affine hv j.isLt
  hQ := Edge.external_poly hv j.isLt 0

theorem edge_bounded (hB : Odd B) (hv : Edge.RepresentsAll hd h w v) (j : Edge.Step w) :
    (edgeFactors hv j).Bounded (edgeH B d) (edgeExternal B d) where
  radix := hB.pos
  multiplier i := ⟨(Edge.multiplier_bounds hB j.isLt i).1,
    (Edge.multiplier_bounds hB j.isLt i).2.1⟩
  ordinary i z := edge_norm (Edge.ordinary_bound hv _ i z)
  quotient i z := edge_norm (Edge.quotient_bound hv j.isLt i z)
  external := edge_external hv j

theorem edge_fits (hB : Odd B) (hv : Edge.RepresentsAll hd h w v) (j : Edge.Step w) (K : ℕ) :
    let F := edgeFactors hv j
    Fits K F.b F.v F.w F.Q (fun _ => edgeShift B d K) (edgeDegree B d K) := by
  intro F
  refine F.fits (edge_bounded hB hv j) ?_ ?_
  · exact shiftSize_mono ((Edge.counts j.isLt).1.trans (Nat.sub_le _ _))
      (Edge.counts j.isLt).2.1
  · rw [Edge.tag_count]
    exact le_rfl

theorem edge_exponent_bound (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (K : ℕ) (u : Word B d) (l : Fin d) (j : Edge.Step w) (s : Edge.Mode w j.val)
    {z : Edge.Axis w j.val → ℤ} (hz : z ∈ Edge.flatBox K w j.val s u l) :
    (∀ i, 0 ≤ (edgeFactors hv j).exponent (edgeShift B d K) s i z) ∧
      ∑ i, ((edgeFactors hv j).exponent (edgeShift B d K) s i z).toNat ≤ edgeDegree B d K :=
  (edgeFactors hv j).exponent_bound (edge_fits hB hv j K) s u l hz

theorem edge_length (hB : Odd B) (K : ℕ) (u : Word B d) (l : Fin d)
    (j : Edge.Step w) (s : Edge.Mode w j.val) (i : Edge.Axis w j.val) :
    len K (Edge.ordinaryCount w j.val) (Edge.multiplier w j.val) s u l i ≤ 2*K+B+2 :=
  len_le (fun r => (Edge.multiplier_bounds hB j.isLt r).2.1) K _ s u l i

abbrev Request (w : Word B d) := Fin d × (Σ j : Edge.Step w, Edge.Mode w j.val)

theorem requests (w : Word B d) : Fintype.card (Request w) ≤ 2*d^2*4^d := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
  have hq : (∑ j : Edge.Step w, Fintype.card (Edge.Mode w j.val)) ≤
      (schedule w).length * 4^d := by
    simpa only [card_univ, Edge.Step, Fintype.card_fin, smul_eq_mul] using
      sum_le_card_nsmul univ (fun j : Edge.Step w => Fintype.card (Edge.Mode w j.val))
        (4^d) (fun j _ => Edge.mode_bound (w := w) j.isLt)
  refine (Nat.mul_le_mul_left d (hq.trans
    (Nat.mul_le_mul_right _ (schedule_length w)))).trans_eq ?_
  ring

theorem branch_requests (w : Word B d) (K : ℕ) :
    Fintype.card (Request w × Fin (edgeNodes B d K)) ≤
      2*d^2*4^d*edgeNodes B d K := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (requests w)

theorem all_requests (w : Word B d) (K : ℕ) :
    Fintype.card (Edge.BoxLabel w × Fin (edgeNodes B d K)) ≤
      2*d^2*2^(5*d)*edgeNodes B d K := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Edge.box_count w)

end ECSolve.Expand
