import ECSolve.ColumnsPrefix

/-!
# Computing the affine index forms

Every required multiplier is below twice the radix power. The carry,
if present, is placed in the last coordinate of the ordinary digit word.
This gives one formula for endpoint sums, single endpoints and chain
arguments, including the degenerate radix one.
-/

namespace ECSolve.Columns

open ECIdentity ECIdentity.Digits Finset

variable {B d m : ℕ} {w : Word B d}

def top (hd : 0 < d) : Fin d := ⟨d-1, by omega⟩

theorem top_succ (hd : 0 < d) : (top hd).val + 1 = d := by
  unfold top
  dsimp only
  omega

def coeff (B : ℕ) (hd : 0 < d) (m : ℕ) (i : Fin d) : ℕ :=
  (m % B^d) / B^i.val % B + if i = top hd then (m / B^d) * B else 0

theorem coeff_expand (hB : 0 < B) (hd : 0 < d) (m : ℕ) :
    expand B (coeff B hd m) = m := by
  have hm : m % B^d < B^d := Nat.mod_lt _ (pow_pos hB _)
  have hl : ∑ i : Fin d, ((m % B^d) / B^i.val % B) * B^i.val = m % B^d := by
    exact number_digits hm
  simp only [expand, coeff, add_mul, sum_add_distrib, hl]
  rw [sum_eq_single_of_mem (top hd) (mem_univ _)]
  · rw [if_pos rfl, mul_assoc, ← pow_succ', top_succ, mul_comm (m / B^d),
      Nat.mod_add_div]
  · intro i _ hi
    rw [if_neg hi, zero_mul]

theorem coeff_le (hB : 0 < B) (hd : 0 < d) (hm : m < 2 * B^d) (i : Fin d) :
    coeff B hd m i ≤ 2*B := by
  have h₁ : (m % B^d) / B^i.val % B < B := Nat.mod_lt _ hB
  have h₂ : m / B^d < 2 := (Nat.div_lt_iff_lt_mul (pow_pos hB _)).mpr hm
  have h₃ : (m / B^d) * B ≤ 1 * B := Nat.mul_le_mul_right _ (by omega)
  unfold coeff
  split <;> omega

theorem admissible_lt (hB : 0 < B) {u : ℕ} (hm : Admissible w m u) : m < 2 * B^d := by
  have he (i : ℕ) : endpoint w i < B^d := (cut_le w i).trans_lt (number_lt w)
  rcases hm with ⟨j,rfl,_⟩|⟨j,rfl,_⟩|⟨j,hj,rfl,_⟩
  · have := he j
    omega
  · have := he j
    have := he (j+1)
    omega
  · have := Nat.pow_le_pow_right hB hj.le
    have := pow_pos hB d
    omega

def forms (B : ℕ) (hd : 0 < d) (h : Col d → ℕ) : Pullback.Forms B d :=
  fun m u z => adjust (first hd) h (coords hd (coeff B hd m) u z)

theorem forms_ok (w : Word B d) (hd : 0 < d) {h : Col d → ℕ} (hr : h (first hd) = 0)
    (hh : ∀ i, h i ≤ 6*d+2) : Edge.RepresentsAll hd h w (forms B hd h) := by
  intro m u hm
  have hB := (Nat.zero_le _).trans_lt (w ⟨0,hd⟩).isLt
  have hc := coeff_le hB hd (admissible_lt hB hm)
  have hu := (admissible_digits hm).1
  have hb (z : Word B d) (i : Col d) :
      |forms B hd h m u z i| ≤ (envelope B d (first hd) i : ℤ) :=
    adjust_bound (coords_bound hd hc hu z) hh i
  refine ⟨adjust_affine _ _ (coords_affine hd _ _), hb,
    fun z => norm_bound hB column_count.le (hb z), ?_⟩
  intro z
  unfold forms
  rw [compensated_index _ _ _ _ _ z hr, coeff_expand hB]
  ext <;> simp

end ECSolve.Columns
