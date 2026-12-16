import ECSolve.PaperThetaSeries

/-! Identify the analytic power series with the Gaussian on a rotated
square lattice of index A²+1. -/
noncomputable section
namespace ECSolve.ShortBox.Theta
open Function UpperHalfPlane
variable {A : ℕ} (z : Label A 1)

abbrev Coset := {u : Pair 1 // residue A u = z}

def byNorm : (Σ j, ↥(slice z j)) ≃ Coset z where
  toFun a := ⟨a.2.val, ((mem_slice _ _ _).mp a.2.property).2⟩
  invFun u := ⟨(normSq u.val).toNat, u.val, (mem_slice _ _ _).mpr
    ⟨(Int.toNat_of_nonneg (show 0 ≤ normSq u.val from
      Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).symm,u.property⟩⟩
  left_inv := by
    rintro ⟨j,u,hu⟩
    have he : (normSq u).toNat = j := by rw [((mem_slice _ _ _).mp hu).1,Int.toNat_natCast]
    subst j
    rfl
  right_inv _ := rfl

theorem coset_sum {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun x : Coset z => q^(normSq x.val).toNat) (series z q) := by
  apply (byNorm z).hasSum_iff.mp
  have he : (fun x : Coset z => q^(normSq x.val).toNat) ∘ byNorm z =
      fun a : Σ j, ↥(slice z j) => q^a.1 := by
    funext a
    change q^(normSq a.2.val).toNat = _
    rw [((mem_slice _ _ _).mp a.2.property).1,Int.toNat_natCast]
  rw [he]
  have ht : Summable (fun a : Σ j, ↥(slice z j) => q^a.1) := by
    apply Summable.of_norm
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    have hs := (converges z hq).summable.norm
    change Summable (fun j => ‖(((slice z j).card:ℚ):ℂ) • q^j‖) at hs
    simpa [tsum_fintype,smul_eq_mul,norm_mul] using hs
  rw [ht.hasSum_iff,ht.tsum_sigma]
  unfold series
  apply tsum_congr
  intro j
  change (∑' _ : ↥(slice z j), q^j) = (((slice z j).card:ℚ):ℂ)*q^j
  simp [tsum_fintype]

def point (p : ℤ × ℤ) : Pair 1 :=
  (fun _ => ((z 0).val:ℤ) + p.1 - A*p.2, fun _ => (A:ℤ)*p.1+p.2)

theorem id_norm (p : ℤ × ℤ) :
    normSq (point z p) = ((A:ℤ)^2+1)*(p.1^2+p.2^2) +
      2*((z 0).val:ℤ)*(p.1-A*p.2) + ((z 0).val:ℤ)^2 := by
  simp [normSq,point]
  ring

theorem id_label (p : ℤ × ℤ) : residue A (point z p) = z := by
  funext i
  rw [Subsingleton.elim i 0]
  have he : (point z p).1 0 + (A:ℤ)*(point z p).2 0 =
      ((z 0).val:ℤ) + ((A:ℤ)^2+1)*p.1 := by unfold point; ring
  change (((point z p).1 0 + (A:ℤ)*(point z p).2 0 : ℤ) : ZMod (A^2+1)) = _
  rw [he,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,add_eq_left,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact dvd_mul_right _ _

def inverse (u : Coset z) : ℤ × ℤ :=
  let k := (u.val.1 0 + (A:ℤ)*u.val.2 0 - (z 0).val) / ((A:ℤ)^2+1)
  (k,u.val.2 0 - A*k)

def rotation : (ℤ × ℤ) ≃ Coset z where
  toFun p := ⟨point z p,id_label z p⟩
  invFun := inverse z
  left_inv p := by
    have he : (point z p).1 0 + (A:ℤ)*(point z p).2 0 - (z 0).val =
        ((A:ℤ)^2+1)*p.1 := by unfold point; ring
    dsimp only [inverse]
    rw [he,Int.mul_ediv_cancel_left _ (by positivity)]
    simp [point]
  right_inv u := by
    have he := congrFun u.property 0
    change ((u.val.1 0 + (A:ℤ)*u.val.2 0 : ℤ) : ZMod (A^2+1)) = z 0 at he
    have hd : ((A:ℤ)^2+1) ∣ u.val.1 0 + (A:ℤ)*u.val.2 0 - (z 0).val := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (A^2+1)).mp
        (show ((u.val.1 0 + (A:ℤ)*u.val.2 0 - (z 0).val : ℤ) : ZMod (A^2+1)) = 0 by
          rw [Int.cast_sub,he,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self])
      push_cast at h
      exact h
    apply Subtype.ext
    change point z (inverse z u) = u.val
    apply Prod.ext <;> funext i <;> rw [Subsingleton.elim i 0] <;> dsimp only [point,inverse]
    · linarith [Int.ediv_mul_cancel hd]
    · ring

theorem rotated_sum (τ : ℍ) :
    HasSum (fun p => (Periodic.qParam 1 τ)^(normSq (point z p)).toNat) (theta z τ) :=
  (rotation z).hasSum_iff.mpr (coset_sum z (Periodic.norm_qParam_lt_one one_pos τ.im_pos))

end ECSolve.ShortBox.Theta
