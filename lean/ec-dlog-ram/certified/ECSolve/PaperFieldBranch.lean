import ECSolve.PaperFieldWeights
import ECSolve.PaperQuotientSplitSeparated

namespace ECSolve.FineDigits.Signed
open ECIdentity Finset ShortBox Lifted Grid
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {M A g m h k D p : ℕ} [CharP K p] {t : R}
    (q : Fin k → Choice g) (u : Fin h → Rˣ) (z : Fin k → Rˣ) (b : Fin k → ℕ)
    (e : Layout (Slots h q) (Fin k) m)

def normalized (K : Type*) [Field K] (l : Level A m) (y : Point m (2*g)) :=
  (∏ i, l.fieldWeight K (index (cutoff A m) (y.1 i))) /
    ((A^2+1:ℕ):K)^Free.count (2*g) (levels e q)

theorem normalized_eq (l : Level A m) (y : Point m (2*g)) :
    normalized q e K l y =
      (Grid.coeff l y:K) / (Free.mass l (2*g) (levels e q):K) := by
  simp only [normalized,Level.fieldWeight,prod_div_distrib,← Int.cast_prod,← coeff_prod,
    prod_const,card_univ,Fintype.card_fin,← div_mul_eq_div_div,Free.mass,Nat.cast_mul,Nat.cast_pow]

theorem field_amplitude (l : Level A m) (hp : p.Prime)
    (ha' : ¬p ∣ A^2+1) (hl : ¬p ∣ l.D)
    (ht : t^(M+1) = 0) (ha : 0 < A) (hb : ∀ j, 0 < b j) (hy : ∀ j, b j ≤ (A^2+1)^g)
    (hc : M ≤ D*((A^2+1)^g)^2) :
    (∑ s ∈ Fintype.piFinset (fun j => signs (q j)),
      ∑ y ∈ Free.space A (radius A m D) (2*g) (levels e q),
        algebraMap K R (normalized q e K l y) *
          separated q u z b e M (A^2+1) t s (output A (levels e q) y)) =
    amplitude q u z b (A^2+1) M t := by
  let N := Free.mass l (2*g) (levels e q)
  have hn : (N:K) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff K p _).mp (Free.regular l hp ha' hl _)
  have he (y) : algebraMap K R (normalized q e K l y) =
      algebraMap K R (N:K)⁻¹ * (Grid.coeff l y:R) := by
    rw [normalized_eq,div_eq_inv_mul,map_mul,map_intCast]
  simp_rw [he,mul_assoc,← mul_sum]
  rw [separated_sum q u z b e l ht ha hb hy hc]
  change algebraMap K R (N:K)⁻¹ * ((N:R)*_) = _
  rw [← mul_assoc,← map_natCast (algebraMap K R) N,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]
end ECSolve.FineDigits.Signed
