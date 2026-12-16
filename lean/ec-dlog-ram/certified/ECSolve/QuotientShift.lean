import ECSolve.QuotientSeries

/-!
# Independent arguments by a common shift

The constant terms of the arguments are distinct. Adding one new
indeterminate to all of them makes the arguments multiplicatively
independent. This uses only evaluation of polynomials at the negatives
of the original constants, including over finite fields.
-/

noncomputable section
namespace ECSolve.Quotient

open PowerSeries ECIdentity ECIdentity.Scales ECIdentity.TateAddition
  ECIdentity.Flatten ECIdentity.Joint

variable {ι R : Type*} [CommRing R] {a : ℕ}

/-- Remove every negative power before passing to a polynomial identity. -/
theorem clear_powers [Fintype ι] {M : Type*} [CommMonoid M] (u : ι → Mˣ)
    (v : ι → ℤ) (h : argument v u = 1) :
    ∏ i, (u i).val ^ (v i).toNat = ∏ i, (u i).val ^ (-v i).toNat := by
  have he : ∏ i, u i ^ (v i).toNat = ∏ i, u i ^ (-v i).toNat := by
    rw [← one_mul (∏ i, u i ^ (-v i).toNat),← h,argument,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← zpow_natCast,← zpow_natCast,← zpow_add]
    congr 1
    omega
  simpa only [Units.coe_prod,Units.val_pow_eq_pow_val] using congrArg Units.val he

theorem independent [Fintype ι] [IsDomain R] {z : ι → R} (hz : Function.Injective z)
    (u : ι → R⟦X⟧ˣ) (hu : ∀ i, (u i).val = C (z i) + X)
    (v : ι → ℤ) (hv : v ≠ 0) : argument v u ≠ 1 := by
  intro h
  let p (i : ι) := Polynomial.C (z i) + Polynomial.X
  have he : ∏ i, p i ^ (v i).toNat = ∏ i, p i ^ (-v i).toNat := by
    apply Polynomial.coe_injective R
    rw [← Polynomial.coeToPowerSeries.ringHom_apply,← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [map_prod,map_pow,Polynomial.coeToPowerSeries.ringHom_apply,p,
      Polynomial.coe_add,Polynomial.coe_C,Polynomial.coe_X,← hu]
    exact clear_powers u v h
  have test (w : ι → ℤ) (i : ι) :
      Polynomial.eval (-z i) (∏ j, p j ^ (w j).toNat) ≠ 0 ↔ w i ≤ 0 := by
    rw [Polynomial.eval_prod,Finset.prod_ne_zero_iff]
    constructor
    · intro hn
      by_contra! hw
      apply hn i (Finset.mem_univ i)
      simp [p,zero_pow (by omega : (w i).toNat ≠ 0)]
    · intro hw j _
      rw [Polynomial.eval_pow]
      by_cases hj : j = i
      · rw [hj,Int.toNat_of_nonpos hw,pow_zero]
        exact one_ne_zero
      apply pow_ne_zero
      simp only [p,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,← sub_eq_add_neg]
      exact sub_ne_zero.mpr (hz.ne hj)
  apply hv
  funext i
  have hh := test v i
  rw [he] at hh
  have hh' := test (fun j => -v j) i
  have hi := hh.symm.trans hh'
  change (v i = 0)
  omega

/-- In the double series ring specialization sets the new, inner
indeterminate to zero. This map reflects invertibility. -/
theorem unit_iff_specialize (x : R⟦X⟧⟦X⟧) :
    IsUnit x ↔ IsUnit (map constantCoeff x) := by
  rw [isUnit_iff_constantCoeff,isUnit_iff_constantCoeff,isUnit_iff_constantCoeff]
  rfl

theorem specialize_extend (x : R⟦X⟧) : map constantCoeff (map C x) = x := by
  ext n
  rw [coeff_map,coeff_map,constantCoeff_C]

theorem specialize_extend_unit (x : R⟦X⟧ˣ) :
    unitMap (map constantCoeff) (unitMap (map C) x) = x := by
  apply Units.ext
  exact specialize_extend x.val

theorem specialize_shift (x : R⟦X⟧) :
    map constantCoeff (map C x + C X) = x := by
  rw [map_add,specialize_extend,map_C,constantCoeff_X,map_zero,add_zero]

def shifted (x : R⟦X⟧ˣ) : R⟦X⟧⟦X⟧ˣ :=
  ((unit_iff_specialize (map C x.val + C X)).mpr (by
    rw [specialize_shift]
    exact x.isUnit)).unit

theorem shifted_val (x : R⟦X⟧ˣ) : (shifted x).val = map C x.val + C X :=
  IsUnit.unit_spec _

theorem shifted_start (x : R⟦X⟧ˣ) : constantCoeff (shifted x).val = C (constantCoeff x.val) + X := by
  rw [shifted_val,map_add,constantCoeff_C]
  rfl

theorem shifted_back (x : R⟦X⟧ˣ) : unitMap (map constantCoeff) (shifted x) = x := by
  apply Units.ext
  rw [unitMap_val,shifted_val,specialize_shift]

variable [Fintype ι] [LinearOrder ι] [IsDomain R]

theorem shifted_free {t : R⟦X⟧} (ht : constantCoeff t = 0)
    (A : Bases R⟦X⟧ ι a) (hz : Function.Injective (fun i => constantCoeff (A.U i).val))
    (g : R⟦X⟧⟦X⟧ˣ) (x : ι → R⟦X⟧⟦X⟧ˣ) (y : ι → ι → R⟦X⟧⟦X⟧ˣ)
    (v : ι → ℤ) (hv : v ≠ 0) :
    seriesNet (map C t) g (shifted ∘ A.U) x y v ≠ 0 := by
  have ht' : constantCoeff (map C t) = 0 := by
    change C (constantCoeff t) = 0
    rw [ht,map_zero]
  rw [seriesNet,value]
  apply mul_ne_zero (Units.ne_zero _)
  intro hh
  have h := congrArg constantCoeff hh
  rw [theta_constant ht',map_zero,sub_eq_zero] at h
  apply independent hz (unitMap (constantCoeff : R⟦X⟧⟦X⟧ →+* R⟦X⟧) ∘ (shifted ∘ A.U))
    (fun i => shifted_start (A.U i)) v hv
  rw [← argument_map]
  exact Units.ext h.symm

end ECSolve.Quotient
