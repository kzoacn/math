import ECSolve.ExpandOrder
import ECSolve.ExpandPath

/-!
# Replacing the abstract edge enumerations

The counts in the original edge interface are retained. The algorithms
here access each ordinary, quotient and external slot in an explicit
order. The resulting products agree by permutation invariance.
-/

namespace ECSolve.Expand

open Finset Polynomial ECIdentity ECIdentity.Digits ECIdentity.Joint ECIdentity.ExplicitPowers

attribute [local instance] Pullback.colOrder

variable {B d : ℕ} {w : Word B d} {v : Pullback.Forms B d} {hd : 0 < d}
    {h : Col d → ℕ}

def ordinaryArg (w : Word B d) (j : Edge.Step w) (i : Fin (Edge.ordinaryCount w j.val)) :=
  Edge.ordinaryArgs w j.val (ordinaryOrder w j i)

def quotientArg (w : Word B d) (j : Edge.Step w) (i : Fin (Edge.quotientCount w j.val)) :=
  Edge.quotientArgs w j.val (quotientOrder w j i)

def ordinaryIndex (w : Word B d) (j : Edge.Step w) (v : Pullback.Forms B d)
    (i : Fin (Edge.ordinaryCount w j.val)) :=
  v (ordinaryArg w j i).1 (ordinaryArg w j i).2

def quotientIndex (w : Word B d) (j : Edge.Step w) (v : Pullback.Forms B d)
    (i : Fin (Edge.quotientCount w j.val)) :=
  v (B^(quotientArg w j i).2) 0

def mult (w : Word B d) (j : Edge.Step w) (i : Fin (Edge.quotientCount w j.val)) :=
  (quotientArg w j i).1

def extIndex (w : Word B d) (j : Edge.Step w) (v : Pullback.Forms B d)
    (i : Fin (Edge.labelCount d)) (z : Word B d) :=
  Pullback.total w v z j.val (labelOrder d i)

def explicitExponent (v : Pullback.Forms B d) (K : ℕ) (u : Word B d) (r : Request w)
    (i : EdgeSlot d) (z : Edge.Axis w r.2.1.val → ℤ) : ℤ :=
  shiftedE (mult w r.2.1) (ordinaryIndex w r.2.1 v)
    (quotientIndex w r.2.1 v) (extIndex w r.2.1 v)
    (fun _ => edgeShift B d K) r.2.2 i (readPoint u z)

noncomputable section

def ordPerm (w : Word B d) (j : Edge.Step w) :=
  (ordinaryOrder w j).trans (Edge.enumerate (Edge.OrdinarySlot w j.val)).symm

def quoPerm (w : Word B d) (j : Edge.Step w) :=
  (quotientOrder w j).trans (Edge.enumerate (Edge.QuotientSlot w j.val)).symm

def extPerm (d : ℕ) := (labelOrder d).trans (Edge.label d).symm

theorem ordinary_reindex (w : Word B d) (j : Edge.Step w) (v : Pullback.Forms B d)
    (i : Fin (Edge.ordinaryCount w j.val)) :
    ordinaryIndex w j v i = Edge.ordinaryForm w j.val v (ordPerm w j i) := by
  simp only [ordinaryIndex, ordinaryArg, Edge.ordinaryForm, Edge.ordinaryArg,
    ordPerm, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem quotient_reindex (w : Word B d) (j : Edge.Step w) (v : Pullback.Forms B d)
    (i : Fin (Edge.quotientCount w j.val)) :
    quotientIndex w j v i = Edge.quotientForm w j.val v (quoPerm w j i) := by
  simp only [quotientIndex, quotientArg, Edge.quotientForm, Edge.quotientArg,
    quoPerm, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem mult_reindex (w : Word B d) (j : Edge.Step w) (i : Fin (Edge.quotientCount w j.val)) :
    mult w j i = Edge.multiplier w j.val (quoPerm w j i) := by
  simp only [mult, quotientArg, Edge.multiplier, Edge.quotientArg,
    quoPerm, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem label_reindex (d : ℕ) (i : Fin (Edge.labelCount d)) :
    labelOrder d i = Edge.label d (extPerm d i) := by
  simp only [extPerm, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem ext_reindex (w : Word B d) (j : Edge.Step w) (v : Pullback.Forms B d)
    (i : Fin (Edge.labelCount d)) :
    extIndex w j v i = Edge.externalForm w j.val v 0 (extPerm d i) := by
  funext z
  simp only [extIndex, label_reindex, Edge.externalForm, Pi.zero_apply, add_zero]

theorem mult_bounds (hB : Odd B) (j : Edge.Step w) (i : Fin (Edge.quotientCount w j.val)) :
    1 ≤ mult w j i ∧ mult w j i ≤ B ∧ Odd (mult w j i) := by
  rw [mult_reindex]
  exact Edge.multiplier_bounds hB j.isLt _

def orderedFactors (hv : Edge.RepresentsAll hd h w v) (j : Edge.Step w) :
    Factors (Col d) B d (Edge.ordinaryCount w j.val) (Edge.quotientCount w j.val)
      (Edge.labelCount d) where
  b := mult w j
  v := ordinaryIndex w j v
  w := quotientIndex w j v
  Q := extIndex w j v
  hv i r := by rw [ordinary_reindex]; exact Edge.ordinary_affine hv _ _ r
  hw i r := by rw [quotient_reindex]; exact Edge.quotient_affine hv j.isLt _ r
  hQ i := by rw [ext_reindex]; exact Edge.external_poly hv j.isLt _ _

theorem ordered_bounds (hB : Odd B) (hv : Edge.RepresentsAll hd h w v) (j : Edge.Step w) :
    (orderedFactors hv j).Bounded (edgeH B d) (edgeExternal B d) := by
  have hb := edge_bounded hB hv j
  unfold orderedFactors
  refine ⟨hB.pos, ?_, ?_, ?_, ?_⟩
  · exact fun i => ⟨(mult_bounds hB j i).1, (mult_bounds hB j i).2.1⟩
  · intro i z
    simp only [ordinary_reindex]
    exact hb.ordinary _ z
  · intro i z
    simp only [quotient_reindex]
    exact hb.quotient _ z
  · intro i z
    simp only [ext_reindex]
    exact hb.external _ z

theorem ordered_fits (hB : Odd B) (hv : Edge.RepresentsAll hd h w v)
    (j : Edge.Step w) (K : ℕ) :
    Fits K (mult w j) (ordinaryIndex w j v) (quotientIndex w j v)
      (extIndex w j v) (fun _ => edgeShift B d K) (edgeDegree B d K) := by
  refine (orderedFactors hv j).fits (ordered_bounds hB hv j) ?_ ?_
  · exact shiftSize_mono ((Edge.counts j.isLt).1.trans (Nat.sub_le _ _))
      (Edge.counts j.isLt).2.1
  · rw [Edge.tag_count]
    exact le_rfl

section Path

variable {L : Type*} [Field L] {z : Col d → L} {o : Col d}
    (P : Chart.Path z o) (hs : Chart.Seeds z o) (c : Edge.Label d → Lˣ)

def orderedBases := pathBases P hs (liftUnits c ∘ labelOrder d)

def orderedSlots (K : ℕ) : EdgeSlot d → L[X] :=
  slotPolys (P.main hs).t (orderedBases P hs c) K

theorem ordered_weighted (w : Word B d) (j : Edge.Step w) (v : Pullback.Forms B d)
    (u : Word B d) (l : Fin d) :
    Flatten.weightedSeries (P.main hs).t (orderedBases P hs c) (mult w j)
      (ordinaryIndex w j v) (quotientIndex w j v) (extIndex w j v) u l =
      ∑ x ∈ box u l, Edge.listed (pathValues P hs (liftUnits c)) w j.val v 0 x := by
  refine sum_congr rfl fun x _ => ?_
  let A := pathValues P hs (liftUnits c)
  change (∏ i, A.W (ordinaryIndex w j v i x)) *
      (∏ i, A.C (mult w j i) (quotientIndex w j v i x)) *
      (∏ i, Boxes.zp (A.c (labelOrder d i)) (extIndex w j v i x)) = Edge.listed A _ _ _ _ _
  rw [Edge.listed]
  simp only [ordinary_reindex, quotient_reindex, mult_reindex, label_reindex, ext_reindex]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
    ((ordPerm w j).prod_comp (fun i => A.W (Edge.ordinaryForm w j.val v i x)))
    ((quoPerm w j).prod_comp (fun i =>
      A.C (Edge.multiplier w j.val i) (Edge.quotientForm w j.val v i x))))
    ((extPerm d).prod_comp (fun i =>
      Boxes.zp (A.c (Edge.label d i)) (Edge.externalForm w j.val v 0 i x)))

end Path
end
end ECSolve.Expand
