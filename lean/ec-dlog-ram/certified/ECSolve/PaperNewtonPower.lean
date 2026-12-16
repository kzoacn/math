import ECSolve.PaperNewtonBasis
import ECSolve.ExpandNodes

/-! Ordinary polynomial representatives for large powers of units.
The degree bound is independent of the sizes of the coefficients in v. -/
noncomputable section
namespace ECSolve.FineDigits.Newton
open ECIdentity Joint Finset Polynomial
open Uniqueness (cut)
open scoped PowerSeries
variable {K : Type*} [Field K] {d : ℕ}

def component (M J : ℕ) (U : (PowerSeries K)ˣ) (b : ℤ) : K[X] :=
  (PowerSeries.trunc (M+1) U.val) ^ (b+J).toNat *
    (PowerSeries.trunc (M+1) (U⁻¹).val)^J

theorem component_cut (M J : ℕ) (U : (PowerSeries K)ˣ) {b : ℤ}
    (hb : b.natAbs ≤ J) :
    cut K M (component M J U b : PowerSeries K) = cut K M (U^b).val := by
  have ht (V : (PowerSeries K)ˣ) :
      cut K M (PowerSeries.trunc (M+1) V.val : PowerSeries K) = cut K M V.val :=
    (Flatten.cut_iff_trunc _ _ _).mpr (PowerSeries.trunc_trunc_of_le _ le_rfl)
  have he : U^(b+J).toNat * (U⁻¹)^J = U^b := by
    rw [← zpow_natCast,show ((b+J).toNat:ℤ) = b+J by omega,zpow_add,zpow_natCast,
      mul_assoc,inv_pow,mul_inv_cancel,mul_one]
  rw [component,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_pow,map_mul,
    map_pow,map_pow,ht,ht,← map_pow,← map_pow,← map_mul,← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val,← Units.val_mul,he]

theorem component_degree (M J : ℕ) (U : (PowerSeries K)ˣ) {b : ℤ}
    (hb : b.natAbs ≤ J) : (component M J U b).natDegree ≤ 3*J*M := by
  have ht (V : (PowerSeries K)ˣ) :
      (PowerSeries.trunc (M+1) V.val).natDegree ≤ M := Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)
  unfold component
  exact natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_pow_le.trans (Nat.mul_le_mul (by omega : (b+J).toNat ≤ 2*J) (ht U)))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (ht U⁻¹)))).trans_eq (by ring))

def representative (M J : ℕ) (U : (PowerSeries K)ˣ) (v : (Fin d → ℤ) → ℤ)
    (x : Fin d → ℤ) : K[X] :=
  ∏ i, component M J (U^coeff v i) (basis x i)

theorem rep_cut (M : ℕ) (U : (PowerSeries K)ˣ) {v : (Fin d → ℤ) → ℤ}
    (hv : Poly id 2 v) {x : Fin d → ℤ} {L : ℕ} (hx : ∀ i, (x i).natAbs ≤ L) :
    cut K M (representative M (L^2+2) U v x : PowerSeries K) = cut K M (U^v x).val := by
  rw [representative,← Polynomial.coeToPowerSeries.ringHom_apply,map_prod,map_prod]
  simp_rw [Polynomial.coeToPowerSeries.ringHom_apply,component_cut M _ _ ((basis_bound hx _).trans (Nat.le_succ _))]
  rw [← map_prod]
  have he : (∏ i, (U^coeff v i)^basis x i) = U^v x := by
    simp_rw [← zpow_mul]
    rw [← formula hv x]
    generalize (univ : Finset (Index d)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [prod_insert hi,sum_insert hi,zpow_add,ih]
  have h := map_prod (Units.coeHom (PowerSeries K))
    (fun i => (U^coeff v i)^basis x i) univ
  rw [he] at h
  exact congrArg (cut K M) h.symm

theorem rep_degree (M : ℕ) (U : (PowerSeries K)ˣ) (v : (Fin d → ℤ) → ℤ)
    {x : Fin d → ℤ} {L : ℕ} (hx : ∀ i, (x i).natAbs ≤ L) :
    (representative M (L^2+2) U v x).natDegree ≤
      (d+d*d+1) * (3*(L^2+2)*M) := by
  refine (natDegree_prod_le _ _).trans ?_
  simpa [Index,Fintype.card_option] using
    (sum_le_sum (s := univ) fun i _ => component_degree M _ (U^coeff v i) ((basis_bound hx i).trans (Nat.le_succ _)))

end ECSolve.FineDigits.Newton
