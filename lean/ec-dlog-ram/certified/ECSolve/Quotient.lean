import ECSolve.QuotientShift
import ECSolve.ExpandPath

/-!
# The regular quotient on a marked path in arbitrary characteristic

The auxiliary variable lives in the coefficient ring, leaving the
degree of the original series variable unchanged. We shift the point
arguments and recompute the single-point normalizations. The pair
and external factors can be carried along unchanged. Specialization
of the two regular formulas then proves equality on every index.
-/

noncomputable section
namespace ECSolve.Quotient

open PowerSeries ECIdentity ECIdentity.TateAddition ECIdentity.Flatten
  ECIdentity.Joint ECIdentity.Uniqueness

variable {ι R K : Type*} [CommRing R] [Field K] {a b : ℕ}

def shiftedSingle (t : R⟦X⟧) (u x : R⟦X⟧ˣ) (hx : x.val = thetaSeries t u) :
    R⟦X⟧⟦X⟧ˣ :=
  ((unit_iff_specialize (thetaSeries (map C t) (shifted u))).mpr (by
    rw [SeriesTransport.theta_map,specialize_extend,shifted_back,← hx]
    exact x.isUnit)).unit

theorem shiftedSingle_val (t : R⟦X⟧) (u x : R⟦X⟧ˣ) (hx : x.val = thetaSeries t u) :
    (shiftedSingle t u x hx).val = thetaSeries (map C t) (shifted u) :=
  IsUnit.unit_spec _

theorem shiftedSingle_back (t : R⟦X⟧) (u x : R⟦X⟧ˣ) (hx : x.val = thetaSeries t u) :
    unitMap (map constantCoeff) (shiftedSingle t u x hx) = x := by
  apply Units.ext
  rw [unitMap_val,shiftedSingle_val,SeriesTransport.theta_map,specialize_extend,shifted_back,hx]

def deform (t : R⟦X⟧) (A : Bases R⟦X⟧ ι a)
    (hx : ∀ i, (A.x i).val = thetaSeries t (A.U i)) : Bases R⟦X⟧⟦X⟧ ι a :=
  { mapBases (map C) A with
    U := shifted ∘ A.U
    x := fun i => shiftedSingle t (A.U i) (A.x i) (hx i) }

theorem deform_back (t : R⟦X⟧) (A : Bases R⟦X⟧ ι a)
    (hx : ∀ i, (A.x i).val = thetaSeries t (A.U i)) :
    mapBases (map constantCoeff) (deform t A hx) = A := by
  simp only [deform,mapBases,Function.comp_def,specialize_extend_unit,shifted_back,
    shiftedSingle_back]

variable [LinearOrder ι] [Fintype ι] {o : ι}

/-- The comparison needs distinct initial argument values, normalized
single-point factors, and the two pivot units of the given frame. -/
theorem regular [IsDomain R] {t : R⟦X⟧} (ht : constantCoeff t = 0)
    (A : Bases R⟦X⟧ ι a) (hx : ∀ i, (A.x i).val = thetaSeries t (A.U i))
    (hz : Function.Injective (fun i => constantCoeff (A.U i).val))
    (F : Frame (ι → ℤ) R⟦X⟧) (hF : F.W = net t A) (he : F.e = axis o)
    (ha : IsUnit F.a) (hs : IsUnit F.s) (hb : Odd b) (v : ι → ℤ) :
    Division.regular F.curve F.W F.e 0 b v = quotientSeries t A b v := by
  have ht' : constantCoeff (map C t) = 0 := by
    change C (constantCoeff t) = 0
    rw [ht,map_zero]
  let B := deform t A hx
  have hW : map constantCoeff ∘ net (map C t) B = F.W := by
    rw [map_net,specialize_extend,deform_back,hF]
  have h₁ : net (map C t) B F.e = 1 := by
    rw [he]
    exact series_single _ _ _ _ o (shiftedSingle_val t _ _ (hx o))
  have hu (w : ι → ℤ) : IsUnit (net (map C t) B w) ↔ IsUnit (F.W w) := by
    rw [unit_iff_specialize,← hW,Function.comp_apply]
  have h₂ : IsUnit (net (map C t) B (F.e+F.e)) := by
    rw [hu,F.two]
    exact ha
  have h₃ : IsUnit (net (map C t) B (F.e+F.e+F.e)) := by
    rw [hu,F.three]
    exact hs.mul (ha.pow 2)
  have h := regular_of_lift constantCoeff ht' B (shifted_free ht A hz B.g B.x B.y)
    F hW h₁ h₂ h₃ hb v
  rw [specialize_extend,deform_back] at h
  exact h

/-- Equality on the actual path for every odd multiplier, including
indices where the net or its double vanishes. -/
theorem path_regular {z : ι → K} (P : Chart.Path z o) (h : Chart.Seeds z o)
    (c : Fin a → K⟦X⟧ˣ) (hb : Odd b) (v : ι → ℤ) :
    Division.regular (P.frame h).curve (P.net h) (axis o) 0 b v =
      quotientSeries (P.main h).t (Expand.pathBases P h c) b v := by
  refine regular (P.main h).ht (Expand.pathBases P h c) (P.single_eq h) ?_
    (P.frame h) rfl rfl (P.unit_a h) (P.unit_s h) hb v
  intro i j hij
  change constantCoeff (P.arg h i).val = constantCoeff (P.arg h j).val at hij
  rw [P.arg_start,P.arg_start] at hij
  by_contra hn
  exact h.sep i j hn (congrArg NodalDet.nodalX hij)

end ECSolve.Quotient
