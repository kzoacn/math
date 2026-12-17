import ECSolve.Chart
import ECSolve.Frame

/-!
# Values of the actual theta net along one coordinate axis
-/

noncomputable section
namespace ECSolve.Chart

open ECIdentity ECIdentity.TateAddition ECIdentity.Scales ECIdentity.Uniqueness PowerSeries

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]

theorem choose_cast {n : ℕ} (hn : 0 < n) :
    chooseTwo (n:ℤ) = (choose n : ℤ) := by
  rw [chooseTwo,choose, Int.natCast_ediv,Nat.cast_mul,Nat.cast_sub hn,Nat.cast_one,
    Nat.cast_ofNat]

theorem scale_axis (g : K⟦X⟧ˣ) (U x : ι → K⟦X⟧ˣ) (y : ι → ι → K⟦X⟧ˣ) (i : ι)
    {j : ℕ} (hj : 0 < j) :
    thetaScale (j • axis i) g U x y * x i ^ (j^2) = g ^ (j^2-1) * U i ^ choose j := by
  have he : j • axis i = dilate (j:ℤ) (axis i) := by
    funext k
    simp [dilate]
  have ht : (j:ℤ)^2-1 = ((j^2-1:ℕ):ℤ) := by
    rw [Nat.cast_sub (by exact Nat.one_le_pow 2 j hj),Nat.cast_one,Nat.cast_pow]
  rw [he,← quotient_mul,quotient_power,axis_eq,basis_scale,basis_argument,choose_cast hj,ht,
    zpow_natCast,zpow_natCast,mul_pow,inv_pow]
  let a := x i ^ (j^2-1)
  have hp : x i ^ (j^2) = a * x i := by
    unfold a
    rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_pow 2 j hj)]
  rw [hp]
  change (a⁻¹ * g ^ (j^2-1) * U i ^ choose j * (x i)⁻¹) * (a * x i) = _
  rw [mul_assoc _ (x i)⁻¹, mul_left_comm (x i)⁻¹, inv_mul_cancel, mul_one,
    mul_comm _ a, ← mul_assoc, ← mul_assoc, mul_inv_cancel,one_mul]

theorem net_axis (t : K⟦X⟧) (g : K⟦X⟧ˣ) (U x : ι → K⟦X⟧ˣ)
    (y : ι → ι → K⟦X⟧ˣ) (i : ι) (hx : (x i).val = thetaSeries t (U i))
    {j : ℕ} (hj : 0 < j) :
    seriesNet t g U x y (j • axis i) * thetaSeries t (U i)^(j^2) =
      g.val^(j^2-1) * (U i).val^choose j * thetaSeries t (U i^j) := by
  have ha : argument (j • axis i) U = U i^j := by
    rw [show j • axis i = dilate (j:ℤ) (axis i) by funext k; simp [dilate],
      argument_dilate,axis_eq,basis_argument,zpow_natCast]
  have h := congrArg Units.val (scale_axis g U x y i hj)
  simp only [Units.val_mul, Units.val_pow_eq_pow_val,hx] at h
  rw [seriesNet,value,ha,mul_right_comm,h]

namespace Model
variable {x : K} {b : Triple K⟦X⟧} (D : Model x b)

theorem entries (U X₀ : ι → K⟦X⟧ˣ) (Y₀ : ι → ι → K⟦X⟧ˣ)
    (i : ι) (hu : U i = D.U) (hx : (X₀ i).val = thetaSeries D.t (U i))
    (j : Fin 3) :
    seriesNet D.t D.g U X₀ Y₀ ((j.val+2) • axis i) = b j := by
  apply ((X₀ i).isUnit.pow ((j.val+2)^2)).mul_right_cancel
  rw [hx,net_axis D.t D.g U X₀ Y₀ i hx (by omega),hu]
  exact D.value j

end Model
end ECSolve.Chart
