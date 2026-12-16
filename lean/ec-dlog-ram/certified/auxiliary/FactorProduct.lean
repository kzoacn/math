import EntryBounds
import RootFactors

/-!
# A bit budget for a product of approximate exterior factors

All approximations can be Gaussian rationals. Their product is exact
before the final dyadic rounding. The absolute error estimate has no
division by the value being approximated.
-/

noncomputable section
namespace BinaryEC.ThetaBox
open Moment Complex

variable {m n h p q H J : ℕ} {x y : ℂ} {u v : GaussianQ}

/-- n is the number of factors, h the bound per input, J the number
of bits per rational approximation, and q the accuracy per input. -/
structure ProductBound (h J q n : ℕ) (x : ℂ) (u : GaussianQ) : Prop where
  exact : ‖x‖ ≤ ((2:ℝ)^(h+1))^n
  approximate : ‖embed u‖ ≤ ((2:ℝ)^(h+1))^n
  size : EntryBits (J*n) u
  error : ‖x-embed u‖ ≤ (n:ℝ) * (((2:ℝ)^(h+1))^n) / 2^q

namespace ProductBound

theorem one (h J q : ℕ) : ProductBound h J q 0 1 1 :=
  ⟨by simp,by simp,EntryBits.one _,by simp⟩

theorem single (hx : ‖x‖ ≤ (2:ℝ)^h) (hu : EntryBits J u)
    (he : ‖x-embed u‖ ≤ 1/(2:ℝ)^q) :
    ProductBound h J q 1 x u := by
  have h0 : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have h1 : ‖x-embed u‖ ≤ 1 := he.trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  refine ⟨by rw [pow_one,pow_succ]; linarith,?_,by rwa [mul_one],?_⟩
  · rw [pow_one,pow_succ]
    rw [norm_sub_rev] at h1
    linarith [norm_le_norm_sub_add (embed u) x]
  · rw [Nat.cast_one,pow_one,one_mul]
    exact he.trans (div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity))

theorem mul (hx : ProductBound h J q n x u) (hy : ProductBound h J q m y v) :
    ProductBound h J q (n+m) (x*y) (u*v) := by
  refine ⟨?_,?_,by rw [Nat.mul_add];exact hx.size.mul hy.size,?_⟩
  · rw [pow_add,norm_mul]
    exact mul_le_mul hx.exact hy.exact (norm_nonneg _) (by positivity)
  · rw [map_mul,pow_add,norm_mul]
    exact mul_le_mul hx.approximate hy.approximate (norm_nonneg _) (by positivity)
  · rw [map_mul,show x*y-embed u * embed v = (x-embed u)*y + embed u*(y-embed v) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Nat.cast_add,pow_add]
    apply (add_le_add (mul_le_mul hx.error hy.exact (norm_nonneg _) (by positivity))
      (mul_le_mul hx.approximate hy.error (norm_nonneg _) (by positivity))).trans
    exact le_of_eq (by ring)

theorem product {ι : Type*} (s : Finset ι) {f : ι → ℂ} {g : ι → GaussianQ}
    (hx : ∀ i ∈ s, ProductBound h J q 1 (f i) (g i)) :
    ProductBound h J q s.card (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one h J q
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.card_insert_of_notMem ha,
      Nat.add_comm s.card]
    exact (hx a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem pow (hx : ProductBound h J q 1 x u) (n : ℕ) :
    ProductBound h J q n (x^n) (u^n) := by
  induction n with
  | zero => simpa only [pow_zero] using one h J q
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hx

theorem final_error (hx : ProductBound h J q n x u) (hq : p + (h+2)*n ≤ q) :
    ‖x - embed u‖ ≤ 1/(2:ℝ)^p := by
  refine hx.error.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
  have hn : (n:ℝ) ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [one_mul]
  calc
    _ ≤ (2:ℝ)^n * (2^(h+1))^n * 2^p := by gcongr
    _ = 2^(p+(h+2)*n) := by
      rw [← pow_mul,← pow_add,← pow_add]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hq

end ProductBound

theorem int_entry {t : ℤ} (ht : |t| ≤ (2:ℤ)^H) : EntryBits H (t:GaussianQ) := by
  refine ⟨1,by decide,Nat.pow_pos (by decide),?_⟩
  rw [ClearedEntry,map_intCast,Nat.cast_one,one_mul]
  exact ⟨intCast_mem _ _,by rw [Complex.norm_intCast];exact_mod_cast ht⟩

#print axioms ProductBound.final_error
#print axioms int_entry
end BinaryEC.ThetaBox
