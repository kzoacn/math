import ECIdentity.Boxes
import Mathlib.Algebra.Order.Ring.Int

/-!
# Duplication of a finite theta sum

The index change `l = j + a`, `l' = j + ε - a` separates the two copies
into one theta constant and one Laurent sum depending on the point.
The assertion is valid in a commutative ring with a nilpotent parameter.
No division by two in the ring is needed.  The cut-off `U` may be smaller
than the nilpotence bound `K`, provided `K < (U + 1) * (U + 2) / 2`.
-/

namespace ECIdentity.Duplication

open Finset ECIdentity.Boxes

variable {R : Type*} [CommRing R]

def degree (l : ℤ) : ℕ := (l * (l-1)).toNat / 2

def leftDegree (e a : ℤ) : ℕ := (a * (a-e)).toNat

def rightDegree (e j : ℤ) : ℕ := (j * (j+e-1)).toNat

lemma consecutive_nonnegative (l : ℤ) : 0 ≤ l * (l-1) := by
  by_cases h : 1 ≤ l
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

lemma twice_degree (l : ℤ) : 2 * (degree l : ℤ) = l * (l-1) := by
  have h := consecutive_nonnegative l
  obtain ⟨m, hm⟩ : ∃ m : ℤ, l * (l-1) = 2 * m := by
    obtain ⟨x, hx⟩ : ∃ x : ℤ, l = 2*x ∨ l = 2*x+1 := ⟨l/2, by omega⟩
    rcases hx with rfl | rfl
    · exact ⟨x * (2*x-1), by ring⟩
    · exact ⟨(2*x+1)*x, by ring⟩
  unfold degree
  omega

theorem quadratic_split (e a j : ℤ) (he : e ∈ Icc (0:ℤ) 1) :
    degree (j+a) + degree (j+e-a) = leftDegree e a + rightDegree e j := by
  have ha : 0 ≤ a*(a-e) := by
    rcases (show e = 0 ∨ e = 1 by rw [mem_Icc] at he; omega) with rfl | rfl
    · rw [sub_zero]; exact mul_self_nonneg _
    · exact consecutive_nonnegative a
  have hj : 0 ≤ j*(j+e-1) := by
    rcases (show e = 0 ∨ e = 1 by rw [mem_Icc] at he; omega) with rfl | rfl
    · rw [add_zero]; exact consecutive_nonnegative j
    · rw [add_sub_cancel_right]; exact mul_self_nonneg _
  have hquad : (j+a)*(j+a-1) + (j+e-a)*(j+e-a-1) =
      2*(a*(a-e) + j*(j+e-1)) := by
    rcases (show e = 0 ∨ e = 1 by rw [mem_Icc] at he; omega) with rfl | rfl <;> ring
  have h₁ := twice_degree (j+a)
  have h₂ := twice_degree (j+e-a)
  unfold leftDegree rightDegree
  omega

lemma sign_even (j : ℤ) : zp (-1:Rˣ) (2*j) = 1 := by
  have h : (-1:Rˣ) ^ (2:ℤ) = 1 := by
    rw [show (2:ℤ) = ((2:ℕ):ℤ) by rfl, zpow_natCast, pow_two]
    simp
  simp [zp, zpow_mul, h]

theorem separate_term (e a j : ℤ) (he : e ∈ Icc (0:ℤ) 1)
    (t : R) (z : Rˣ) (b : ℕ) :
    (B t (j+a) * zp z ((b:ℤ)*(j+a))) *
      (B t (j+e-a) * zp z ((b:ℤ)*(j+e-a))) =
    zp (-1:Rˣ) e * t^leftDegree e a *
      (t^rightDegree e j * zp z ((b:ℤ)*(2*j+e))) := by
  have hq := quadratic_split e a j he
  rw [B_quadratic, B_quadratic]
  calc
    _ = (zp (-1:Rˣ) (j+a) * zp (-1:Rˣ) (j+e-a)) *
        (t^degree (j+a) * t^degree (j+e-a)) *
        (zp z ((b:ℤ)*(j+a)) * zp z ((b:ℤ)*(j+e-a))) := by
      unfold degree
      ring
    _ = _ := by
      rw [← zp_add, ← pow_add, ← zp_add,
        show j+a+(j+e-a) = 2*j+e by ring, zp_add, sign_even, one_mul, hq,
        show (b:ℤ)*(j+a) + (b:ℤ)*(j+e-a) = (b:ℤ)*(2*j+e) by ring, pow_add]
      ring

lemma tri_mono {i j : ℕ} (h : i ≤ j) : tri i ≤ tri j :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))

theorem window_sufficient {K U : ℕ} (h : 2*K ≤ U^2) : K < tri (U+1) := by
  have h' : (U+1)*(U+1+1) = U^2+3*U+2 := by ring
  unfold tri
  omega

theorem fine_A {K U : ℕ} {t : R} (ht : t^(K+1) = 0)
    (hU : K < tri (U+1)) {n : ℕ} (hn : U < n) : A t n = 0 := by
  rw [A, pow_eq_zero_of_le (Nat.le_trans hU (tri_mono hn)) ht, mul_zero]

theorem fine_vanish {K U : ℕ} {t : R} (ht : t^(K+1) = 0)
    (hU : K < tri (U+1)) {l : ℤ} (hl : l ∉ spanIdx U) : B t l = 0 := by
  rw [spanIdx, mem_Icc] at hl
  rw [B]
  split
  · exact fine_A ht hU (by omega)
  · rw [fine_A ht hU (by omega), neg_zero]

theorem shorten {K U : ℕ} {t : R} (ht : t^(K+1) = 0)
    (hU : K < tri (U+1)) (z : Rˣ) (b : ℕ) :
    theta K t z b = theta U t z b := by
  unfold theta
  rcases le_total K U with h | h
  · apply sum_subset
    · intro l hl
      rw [spanIdx, mem_Icc] at hl ⊢
      omega
    · intro l _ hl
      rw [spanIdx, mem_Icc] at hl
      rw [B_outside ht l (by omega), zero_mul]
  · symm
    apply sum_subset
    · intro l hl
      rw [spanIdx, mem_Icc] at hl ⊢
      omega
    · intro l _ hl
      rw [fine_vanish ht hU hl, zero_mul]

/-- Reindex a pair of finite sums with zero extension outside the index interval.
The floor in the inverse is ordinary Euclidean integer division. -/
theorem reindex {S : Type*} [AddCommMonoid S] (U : ℕ) (f : ℤ → ℤ → S)
    (hf : ∀ i j, i ∉ spanIdx U ∨ j ∉ spanIdx U → f i j = 0) :
    (∑ e ∈ Icc (0:ℤ) 1, ∑ a ∈ spanIdx U, ∑ j ∈ spanIdx U,
      f (j+a) (j+e-a)) = ∑ l ∈ spanIdx U, ∑ r ∈ spanIdx U, f l r := by
  let square := spanIdx U ×ˢ spanIdx U
  let rect := Icc (0:ℤ) 1 ×ˢ square
  let φ (p : ℤ × ℤ × ℤ) := (p.2.2+p.2.1, p.2.2+p.1-p.2.1)
  let ψ (q : ℤ × ℤ) := ((q.1+q.2)%2, q.1-(q.1+q.2)/2, (q.1+q.2)/2)
  let val (p : ℤ × ℤ × ℤ) := f (φ p).1 (φ p).2
  let good := rect.filter (fun p => φ p ∈ square)
  have htrim : ∑ p ∈ good, val p = ∑ p ∈ rect, val p := by
    apply sum_subset (filter_subset _ _)
    intro p hp hbad
    have h : φ p ∉ square := fun h => hbad (mem_filter.mpr ⟨hp,h⟩)
    rw [show square = spanIdx U ×ˢ spanIdx U by rfl, mem_product] at h
    exact hf _ _ (not_and_or.mp h)
  have hrect : ∑ p ∈ rect, val p = ∑ e ∈ Icc (0:ℤ) 1, ∑ a ∈ spanIdx U,
      ∑ j ∈ spanIdx U, f (j+a) (j+e-a) := by
    simp only [rect, square, sum_product, val, φ]
  have hsquare : ∑ p ∈ square, f p.1 p.2 =
      ∑ l ∈ spanIdx U, ∑ r ∈ spanIdx U, f l r := by
    simp only [square, sum_product]
  rw [← hrect, ← htrim, ← hsquare]
  refine sum_bij' (fun p _ => φ p) (fun q _ => ψ q) ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro p hp
    exact (mem_filter.mp hp).2
  · rintro ⟨i,j⟩ h
    simp only [square, spanIdx, mem_product, mem_Icc] at h
    simp only [good, rect, square, spanIdx, mem_filter, mem_product, mem_Icc, φ, ψ]
    omega
  · rintro ⟨e,a,j⟩ h
    simp only [good, rect, square, spanIdx, mem_filter, mem_product, mem_Icc, φ] at h
    simp only [ψ, φ, Prod.mk.injEq]
    omega
  · rintro ⟨i,j⟩ _
    simp only [ψ, φ, Prod.mk.injEq]
    omega

/-- The point-independent constant for either parity. -/
def constant (U : ℕ) (t : R) (e : ℤ) : R :=
  ∑ a ∈ spanIdx U, t^leftDegree e a

/-- A square only requires one Laurent index and a choice of parity. -/
theorem theta_square_fine {K U : ℕ} {t : R} (ht : t^(K+1) = 0)
    (hU : K < tri (U+1)) (z : Rˣ) (b : ℕ) :
    (theta K t z b)^2 =
      ∑ e ∈ Icc (0:ℤ) 1, zp (-1:Rˣ) e * constant U t e *
        ∑ j ∈ spanIdx U, t^rightDegree e j * zp z ((b:ℤ)*(2*j+e)) := by
  let f (l r : ℤ) := (B t l * zp z ((b:ℤ)*l)) * (B t r * zp z ((b:ℤ)*r))
  have hf : ∀ l r, l ∉ spanIdx U ∨ r ∉ spanIdx U → f l r = 0 := by
    intro l r h
    unfold f
    rcases h with h | h
    · rw [fine_vanish ht hU h, zero_mul, zero_mul]
    · rw [fine_vanish ht hU h, zero_mul, mul_zero]
  rw [shorten ht hU, pow_two, theta, sum_mul]
  simp_rw [mul_sum]
  change (∑ l ∈ spanIdx U, ∑ r ∈ spanIdx U, f l r) = _
  rw [← reindex U f hf]
  refine sum_congr rfl ?_
  intro e he
  rw [constant]
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun a _ => separate_term e a j he t z b))

theorem theta_square {K : ℕ} {t : R} (ht : t^(K+1) = 0) (z : Rˣ) :
    (theta K t z 1)^2 =
      ∑ e ∈ Icc (0:ℤ) 1, zp (-1:Rˣ) e * constant K t e *
        ∑ j ∈ spanIdx K, t^rightDegree e j * zp z (2*j+e) := by
  have hK : K < tri (K+1) := le_tri (K+1)
  simpa only [Nat.cast_one, one_mul] using theta_square_fine ht hK z 1

/-!
## The same cutoff for the regularized Lambert quotient

The geometric index `k` of the two tails stays in `[0,K]`. The other
indices can use the short bound `U` uniformly, for all units `z`.
-/

lemma sum_change {ι S : Type*} [DecidableEq ι] [AddCommMonoid S]
    (s r : Finset ι) (f : ι → S)
    (hs : ∀ i ∈ s, i ∉ r → f i = 0)
    (hr : ∀ i ∈ r, i ∉ s → f i = 0) :
    ∑ i ∈ s, f i = ∑ i ∈ r, f i := by
  trans ∑ i ∈ s ∩ r, f i
  · symm
    apply sum_subset inter_subset_left
    intro i hi hi'
    exact hs i hi (fun h => hi' (mem_inter.mpr ⟨hi,h⟩))
  · apply sum_subset inter_subset_right
    intro i hi hi'
    exact hr i hi (fun h => hi' (mem_inter.mpr ⟨h,hi⟩))

theorem rectSum_fine {K U : ℕ} {t : R} (ht : t^(K+1) = 0)
    (hU : K < tri (U+1)) (z : Rˣ) (b : ℕ) :
    rectSum U t z b = geomTheta K t z b := by
  let f (j : ℕ) (u : ℤ) := ∑ r ∈ range b, A t j * zp z ((b:ℤ)*u+r)
  have hv : ∀ (j : ℕ) (u : ℤ), U < j → f j u = 0 := by
    intro j u h
    simp [f, fine_A ht hU h]
  trans geomTheta U t z b
  · rw [rectSum, rectangle_eq_triangle U f hv, geomTheta]
    simp only [f, block, mul_sum]
  · unfold geomTheta
    apply sum_change
    · intro i _ hi
      rw [mem_range] at hi
      rw [A_vanish ht (by omega), zero_mul]
    · intro i _ hi
      rw [mem_range] at hi
      rw [fine_A ht hU (by omega), zero_mul]

def fineTail (K U : ℕ) (t : R) (z : Rˣ) (b : ℕ) (shift : ℕ → ℤ) : R :=
  ∑ l ∈ spanIdx U, ∑ ν ∈ Icc 1 U, ∑ k ∈ range (K+1),
    B t l * Boxes.K t ν k * zp z ((b:ℤ)*l+shift k)

theorem tail_fine {K U : ℕ} {t : R} (ht : t^(K+1) = 0)
    (hU : K < tri (U+1)) (z : Rˣ) (b : ℕ) (shift : ℕ → ℤ) :
    fineTail K U t z b shift = tailBox K t z b shift := by
  let T (l : ℤ) (ν k : ℕ) :=
    B t l * Boxes.K t ν k * zp z ((b:ℤ)*l+shift k)
  trans ∑ l ∈ spanIdx K, ∑ ν ∈ Icc 1 U, ∑ k ∈ range (K+1), T l ν k
  · unfold fineTail
    apply sum_change
    · intro l _ hl
      simp only [fine_vanish ht (le_tri (K+1)) hl, zero_mul, sum_const_zero]
    · intro l _ hl
      simp only [fine_vanish ht hU hl, zero_mul, sum_const_zero]
  · unfold tailBox
    refine sum_congr rfl ?_
    intro l _
    apply sum_change
    · intro ν hν hν'
      rw [mem_Icc] at hν hν'
      have hz : A t ν = 0 := A_vanish ht (by omega)
      simp only [T, Boxes.K, hz, zero_mul, mul_zero, sum_const_zero]
    · intro ν hν hν'
      rw [mem_Icc] at hν hν'
      have hz : A t ν = 0 := fine_A ht hU (by omega)
      simp only [T, Boxes.K, hz, zero_mul, mul_zero, sum_const_zero]

/-- Four smaller boxes give exactly the same regular quotient multiplied
by the finite Jacobi product, including at `z = 1`. -/
theorem fourBoxes_fine {K U : ℕ} {t : R} (ht : t^(K+1) = 0)
    (hU : K < tri (U+1)) (z : Rˣ) (b : ℕ) :
    rectSum U t z b + (fineTail K U t z b (fun k => k) -
      fineTail K U t z b (fun k => -(k:ℤ)-1)) =
    normalized ht z b * ∏ n ∈ range K, (1-t^(n+1))^3 := by
  rw [← fourBoxes_normalization ht z b, fourBoxes, rectSum_eq ht,
    rectSum_fine ht hU, tail_fine ht hU, tail_fine ht hU]

#print axioms quadratic_split
#print axioms separate_term
#print axioms window_sufficient
#print axioms fine_vanish
#print axioms shorten
#print axioms reindex
#print axioms theta_square_fine
#print axioms theta_square
#print axioms rectSum_fine
#print axioms tail_fine
#print axioms fourBoxes_fine

end ECIdentity.Duplication
