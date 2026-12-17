import ECSolve.PaperGuard

/-! # Removing odd frequency reciprocals at the shared nodes (§7.4)

The two finite indices on each axis enter the exponent as extra integer
coordinates. The only product expansion over endpoint choices has 2^d terms.
-/
noncomputable section
namespace ECSolve.HalfGrid
open Real Finset

def oddMode (j : ℤ) : ℂ := 2*(j:ℂ)+1
def ratio (P : ℕ) (j : ℤ) := Complex.exp ((π:ℂ)*Complex.I*oddMode j / P)
def sample (P : ℕ) (j : ℤ) := (1/(P:ℂ)) / (ratio P j - 1)

theorem antiperiodic {P : ℕ} (hp : 0 < P) (j : ℤ) : ratio P j ^ P = -1 := by
  unfold ratio
  rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (by positivity : (P:ℂ) ≠ 0)]
  rw [show (π:ℂ)*Complex.I*oddMode j = j * (2 * (π:ℂ) * Complex.I) + π * Complex.I by
    unfold oddMode; ring]
  rw [Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I,
    Complex.exp_pi_mul_I, one_zpow, one_mul]

theorem reciprocal {P : ℕ} (hp : 0 < P) (j : ℤ) :
    sample P j = -(1/(2*(P:ℂ))) * ∑ k : Fin P, ratio P j ^ k.val := by
  have hn : ratio P j ≠ 1 := by
    intro he
    have h := antiperiodic hp j
    rw [he, one_pow] at h
    norm_num at h
  rw [sample, div_eq_iff (sub_ne_zero.mpr hn), Fin.sum_univ_eq_sum_range
    (fun k => ratio P j ^ k), mul_assoc, geom_sum_mul, antiperiodic hp j]
  ring

def freq {J : ℕ} (j : Fin (2*J)) : ℤ := (j.val:ℤ) - J

def gaussian (D : ℕ) (j : ℤ) : ℂ :=
  -(π:ℂ) * oddMode j ^ 2 / (4 * (D:ℂ)^2)

def oscillation (D : ℕ) (j : ℤ) (x : ℂ) : ℂ :=
  (π:ℂ) * Complex.I * oddMode j * x / D

def mode (D P : ℕ) (j : ℤ) (k : Fin P) (x : ℂ) : ℂ :=
  gaussian D j + oscillation D j x + oscillation P j k.val

def endpoint (x y : ℂ) (e : Bool) := if e then x else y
def sign (e : Bool) : ℂ := if e then 1 else -1

def window (J D P : ℕ) (x y : ℂ) :=
  ∑ j : Fin (2*J), Complex.exp (gaussian D (freq j)) *
    (Complex.exp (oscillation D (freq j) x) - Complex.exp (oscillation D (freq j) y)) *
    sample P (freq j)

theorem mode_eq (D P : ℕ) (j : ℤ) (k : Fin P) (x : ℂ) :
    Complex.exp (mode D P j k x) =
      Complex.exp (gaussian D j) * Complex.exp (oscillation D j x) * ratio P j ^ k.val := by
  rw [mode, Complex.exp_add, Complex.exp_add, ratio, ← Complex.exp_natCast_mul,
    show oscillation P j (k.val:ℂ) = k.val * ((π:ℂ)*Complex.I*oddMode j / P) by
      unfold oscillation; ring]

abbrev Pair (J P : ℕ) := Fin (2*J) × Fin P

theorem split_window (J D : ℕ) {P : ℕ} (hp : 0 < P) (x y : ℂ) :
    window J D P x y = ∑ e : Bool, (-(1/(2*(P:ℂ))) * sign e) *
      ∑ u : Pair J P, Complex.exp (mode D P (freq u.1) u.2 (endpoint x y e)) := by
  simp only [window, Fintype.sum_bool, endpoint, sign, ite_true, Bool.false_eq_true, ite_false,
    Fintype.sum_prod_type, Finset.mul_sum, ← sum_add_distrib, reciprocal hp, mode_eq]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

variable {d : ℕ}

def exponent (J D P : ℕ) (x y : Fin d → ℂ) (e : Fin d → Bool) (u : Fin d → Pair J P) :=
  ∑ i, mode D P (freq (u i).1) (u i).2 (endpoint (x i) (y i) (e i))

def coefficient (P : ℕ) (e : Fin d → Bool) :=
  ∏ i, (-(1/(2*(P:ℂ))) * sign (e i))

theorem joint (J D : ℕ) {P : ℕ} (hp : 0 < P) (x y : Fin d → ℂ) :
    ∏ i, window J D P (x i) (y i) =
      ∑ e, coefficient P e * ∑ u, Complex.exp (exponent J D P x y e u) := by
  simp_rw [split_window J D hp]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro e _
  rw [prod_mul_distrib, Fintype.prod_sum]
  simp only [coefficient, exponent, Complex.exp_sum]

theorem coeff_norm (P : ℕ) (e : Fin d → Bool) :
    ‖coefficient P e‖ = (1/(2*(P:ℝ)))^d := by
  have hs (b : Bool) : ‖sign b‖ = 1 := by cases b <;> simp [sign]
  simp [coefficient, norm_prod, hs]

theorem coefficient_mass {P : ℕ} (hp : 0 < P) :
    ∑ e : Fin d → Bool, ‖coefficient P e‖ ≤ 1 := by
  simp only [coeff_norm, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
  apply pow_le_one₀ (by positivity)
  rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
  exact le_mul_of_one_le_right (by norm_num) (by exact_mod_cast hp)

end ECSolve.HalfGrid
