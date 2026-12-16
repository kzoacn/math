import ECSolve.Division

/-!
# Exact values at a relation

At W(v) = 0, the three-term identity becomes a multiplicative second
difference. The odd subsequence at 2e has a formula with no sign choice.
This is enough to sum all the edges passing through the relation.
-/

noncomputable section
namespace ECSolve.Frame

open ECIdentity.Division

variable {A K : Type*} [AddCommGroup A] [Field K] (F : Frame A K)

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + n

theorem tri_eq (n : ℕ) : 2 * tri n + n = n^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      _ = (2 * tri n + n) + 2*n + 1 := by rw [tri]; ring
      _ = _ := by rw [ih]; ring

theorem X_neg (v : A) : F.X (-v) = F.X v := by
  rw [X, X, show -v+F.e = -(v-F.e) by abel, show -v-F.e = -(v+F.e) by abel,
    F.odd, F.odd, neg_mul_neg, mul_comm]

/-- Scalar second differences along any nonvanishing translate of the period. -/
theorem ratio {v : A} (hv : F.W v = 0) (u : A) (hn : ∀ k : ℕ, F.W (k • v + u) ≠ 0)
    (n : ℕ) :
    F.W ((n+1) • v + u) * F.W u =
      F.W (n • v + u) * F.W (v+u) * F.X v ^ n := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    have hp := F.polar ((n+1) • v + u) v
    rw [hv, show (n+1) • v + u + v = (n+1+1) • v + u by rw [succ_nsmul _ (n+1)]; abel,
      show (n+1) • v + u - v = n • v + u by rw [succ_nsmul]; abel] at hp
    apply mul_right_cancel₀ (hn n)
    rw [pow_succ]
    linear_combination F.W u * hp + F.X v * F.W ((n+1) • v + u) * ih

theorem period_squares {v : A} (hv : F.W v = 0)
    (hn : ∀ k : ℕ, F.W (k • v + F.e) ≠ 0) (n : ℕ) :
    F.W (n • v + F.e) = F.W (v+F.e)^n * F.X v ^ tri n := by
  induction n with
  | zero => simp [F.one,tri]
  | succ n ih =>
    have h := F.ratio hv F.e hn n
    rw [F.one, mul_one, ih] at h
    rw [h, tri, pow_succ, pow_add]
    ring

theorem sign_free {v : A} (hv : F.W v = 0) (hm : F.W (v-F.e) ≠ 0) :
    F.X v * F.W (v+(F.e+F.e))^2 = F.a^2 * (F.W (v+F.e)^2)^2 := by
  have h := F.trace v
  have g := F.somos v
  rw [hv, Y, Ybar] at h
  rw [hv] at g
  rw [X, ← add_assoc]
  apply mul_left_cancel₀ hm
  linear_combination -F.W (v+F.e) * F.W (v+F.e+F.e) * h + F.W (v+F.e)^3 * g

theorem by_two {v : A} (hv : F.W v = 0) (hm : F.W (v-F.e) ≠ 0)
    (hn : ∀ k : ℕ, F.W (k • v + (F.e+F.e)) ≠ 0) (n : ℕ) :
    F.W ((n+2) • v + (F.e+F.e)) =
      F.W (n • v + (F.e+F.e)) * (F.W (v+F.e)^2)^2 * F.X v^(2*n) := by
  have h := F.ratio hv _ hn n
  have g := F.ratio hv _ hn (n+1)
  rw [F.two] at h g
  rw [pow_succ] at g
  rw [two_mul, pow_add]
  apply mul_right_cancel₀ (pow_ne_zero 2 F.ha)
  linear_combination
    F.a * g + F.W (v+(F.e+F.e)) * F.X v^n * F.X v * h +
      F.W (n • v+(F.e+F.e)) * (F.X v^n)^2 * F.sign_free hv hm

theorem odd_values {v : A} (hv : F.W v = 0) (hm : F.W (v-F.e) ≠ 0)
    (hn : ∀ k : ℕ, F.W (k • v + (F.e+F.e)) ≠ 0) (k : ℕ) :
    F.W ((2*k+1) • v + (F.e+F.e)) =
      F.W (v+(F.e+F.e)) * (F.W (v+F.e)^2)^(2*k) * F.X v^(2*k^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega, F.by_two hv hm hn, ih,
      show 2*(k+1)^2 = 2*k^2 + 2*(2*k+1) by ring, pow_add, Nat.mul_succ, pow_add]
    ring

theorem X_smul {v : A} (hv : F.W v = 0)
    (hn : ∀ k : ℕ, F.W (k • v + F.e) ≠ 0) (hm : ∀ k : ℕ, F.W (k • (-v) + F.e) ≠ 0)
    (n : ℕ) : F.X (n • v) = F.X v ^ (n^2) := by
  have h := F.period_squares hv hn n
  have g := F.period_squares (v := -v) (by rw [F.odd,hv,neg_zero]) hm n
  rw [smul_neg, show -(n • v)+F.e = -(n • v-F.e) by abel,
    show -v+F.e = -(v-F.e) by abel,F.odd,F.odd,F.X_neg] at g
  rw [X, ← mul_neg, h, g, ← tri_eq, pow_add, two_mul, pow_add]
  conv_rhs => arg 2; rw [X, ← mul_neg, mul_pow]
  ring

theorem edges_degree {i j k : ℕ} (hij : i ≤ j) (ho : Odd (j-i))
    (h : j+i = 2*k+1) :
    formalDegree (j-i) + 2*k^2 = 2*tri i + 2*tri j := by
  have hd := two_degree_add_one ho
  have ht := tri_eq i
  have hu := tri_eq j
  have hc : (j-i)^2 + (j+i)^2 = 2*(i^2+j^2) := by
    have hji := Nat.sub_add_cancel hij
    generalize j-i = d at *
    subst j
    ring
  rw [h] at hc
  have he : (2*k+1)^2 = 4*k^2+2*(j+i)-1 := by
    rw [h]
    have hy : 4*k^2+2*(2*k+1) = (2*k+1)^2+1 := by ring
    omega
  omega

end ECSolve.Frame
