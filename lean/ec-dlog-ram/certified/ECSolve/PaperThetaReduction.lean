import ECSolve.PaperThetaFinite

/-! Reduction of rational shell weights away from a common denominator.
This does not cover primes dividing that denominator. -/
namespace ECSolve.ShortBox.Theta
open Finset
variable {A m H : ℕ}

theorem clear_denominators (c : Fin (H+1) → ℚ)
    (hc : ∀ z : Label A m, ∑ j, c j * coeff A z j = 1) :
    ∃ D : ℕ, 0 < D ∧ ∃ w : Fin (H+1) → ℤ,
      ∀ z : Label A m, ∑ j, w j * ((slice z j).card:ℤ) = D := by
  let D := ∏ j, (c j).den
  have hd (j) : (c j).den ∣ D := dvd_prod_of_mem _ (mem_univ j)
  choose a ha using hd
  let w := fun j => (c j).num * (a j:ℤ)
  have he (j) : (w j:ℚ) = D * c j := by
    unfold w
    rw [Int.cast_mul,Int.cast_natCast,← Rat.mul_den_eq_num,ha j,Nat.cast_mul]
    ring
  refine ⟨D,prod_pos (fun _ _ => Rat.den_pos _),w,fun z => ?_⟩
  apply (Int.cast_injective (α := ℚ))
  push_cast
  simp_rw [he,mul_assoc]
  rw [← mul_sum]
  change (D:ℚ) * (∑ j, c j * coeff A z j) = _
  rw [hc,mul_one]

theorem reduce (c : Fin (H+1) → ℚ)
    (hc : ∀ z : Label A m, ∑ j, c j * coeff A z j = 1) :
    ∃ D : ℕ, 0 < D ∧ ∀ p : ℕ, ∀ [Fact p.Prime], ¬ p ∣ D →
      ∃ w : Fin (H+1) → ZMod p, ∀ z : Label A m, ∑ j, w j * counts A H (ZMod p) z j = 1 := by
  obtain ⟨D,hd,w,hw⟩ := clear_denominators c hc
  refine ⟨D,hd,fun p _ hp => ?_⟩
  have hn : (D:ZMod p) ≠ 0 := fun he => hp ((ZMod.natCast_eq_zero_iff D p).mp he)
  refine ⟨fun j => (D:ZMod p)⁻¹ * w j, fun z => ?_⟩
  have hcount (j : Fin (H+1)) : counts A H (ZMod p) z j = ((slice z j).card:ZMod p) := by
    have e := truncate A H z j
    unfold counts coeff at e
    unfold counts at e
    have eq := Nat.cast_injective (R := ℚ) e
    exact congrArg (Nat.cast : ℕ → ZMod p) eq
  have he := congrArg (Int.cast : ℤ → ZMod p) (hw z)
  push_cast at he
  simp_rw [hcount,mul_assoc]
  rw [← mul_sum,he,inv_mul_cancel₀ hn]

theorem finite_prime_weights (A m : ℕ) :
    ∃ H D : ℕ, 0 < D ∧ ∀ p : ℕ, ∀ [Fact p.Prime], ¬ p ∣ D →
      ∃ w : Fin (H+1) → ZMod p, ∀ z : Label A m, ∑ j, w j * counts A H (ZMod p) z j = 1 := by
  obtain ⟨H,c,hc⟩ := finite_weights A m
  exact ⟨H,reduce c hc⟩

end ECSolve.ShortBox.Theta
