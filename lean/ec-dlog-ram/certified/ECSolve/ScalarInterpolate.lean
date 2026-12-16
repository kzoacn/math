import ECSolve.ScalarSamples

/-!
# Phase coefficients from in-box samples

The returned integer polynomial agrees with twice the requested
exponent on the translated box. Each coefficient is computed by a
fixed number of integer additions and subtractions.
-/

namespace ECSolve.Scalar

open Finset

variable {σ : Type*} {d : ℕ}

namespace Newton

def second (v : (Fin d → ℤ) → ℤ) (i j : Fin d) : ℤ :=
  v (step i + step j) + v 0 - v (step i) - v (step j)

def first (v : (Fin d → ℤ) → ℤ) (i : Fin d) : ℤ :=
  2 * (v (step i) - v 0) - second v i i

private theorem step_le {x : Fin d → ℤ} (hx : 0 ≤ x) {i : Fin d} (hi : x i ≠ 0) :
    step i ≤ x := by
  intro j
  have hj : 0 ≤ x j := hx j
  by_cases h : i = j
  · subst j
    simp only [step, if_true]
    omega
  · simpa only [step, if_neg h] using hj

private theorem pair_le {x : Fin d → ℤ} (hx : 0 ≤ x) {i j : Fin d}
    (hw : weight x i j ≠ 0) : step i + step j ≤ x := by
  have hi : x i ≠ 0 := fun h => hw (by simp [weight, h])
  have hj : x j ≠ step i j := fun h => hw (by simp [weight, h])
  intro k
  have hk : 0 ≤ x k := hx k
  simp only [Pi.add_apply, step] at *
  by_cases he : i = j
  · subst j
    by_cases h : i = k
    · subst k
      simp only [if_true] at *
      omega
    · simp only [if_neg h, zero_add]
      exact hk
  · simp only [if_neg he] at hj
    by_cases h : i = k
    · subst k
      simp only [if_true, if_neg (Ne.symm he), add_zero]
      omega
    · simp only [if_neg h, zero_add]
      exact step_le hx hj k

theorem error_congr (B : Domain σ d) {x : Fin d → ℤ} (hx : B.Inside x)
    {f g : Data d} (h : ∀ y, B.Inside y → f y = g y) :
    error x f = error x g := by
  have hx₀ : 0 ≤ x := fun j => (hx j).1
  have h₀ := h 0 (B.inside_mono hx le_rfl hx₀)
  have hs (i : Fin d) (hi : step i ≤ x) : f (step i) = g (step i) :=
    h _ (B.inside_mono hx (fun j => by simp [step]; split <;> omega) hi)
  simp only [error, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h₀, h x hx]
  refine congrArg₂ (· - ·) (congrArg (_ - ·) (sum_congr rfl ?_)) (sum_congr rfl ?_)
  · intro i _
    by_cases hi : x i = 0
    · simp [hi]
    · rw [hs i (step_le hx₀ hi)]
  · intro i _
    apply sum_congr rfl
    intro j _
    by_cases hw : weight x i j = 0
    · rw [hw, zero_mul, zero_mul]
    have hp := pair_le hx₀ hw
    have hi : 0 ≤ step i := fun k => by simp [step]; split <;> omega
    have hj : 0 ≤ step j := fun k => by simp [step]; split <;> omega
    rw [h _ (B.inside_mono hx (add_nonneg hi hj) hp),
      hs i ((le_add_of_nonneg_right hj).trans hp), hs j ((le_add_of_nonneg_left hi).trans hp)]

theorem integer_formula (v : (Fin d → ℤ) → ℤ) (x : Fin d → ℤ)
    (h : error x (fun y => (v y : ℚ)) = 0) :
    2 * v 0 + (∑ i, first v i * x i) + (∑ i, ∑ j, second v i j * x i * x j) =
      2 * v x := by
  have hi : 2 * (v x - v 0) - (∑ i, 2 * x i * (v (step i) - v 0)) -
      (∑ i, ∑ j, x i * (x j - step i j) * second v i j) = 0 := by
    apply Int.cast_injective (α := ℚ)
    simpa only [error, AddMonoidHom.coe_mk, ZeroHom.coe_mk, weight, second, Int.cast_mul,
      Int.cast_sub, Int.cast_add, Int.cast_zero, Int.cast_ofNat, Int.cast_sum] using h
  have hrow (i : Fin d) :
      first v i * x i + (∑ j, second v i j * x i * x j) =
      2 * x i * (v (step i) - v 0) + ∑ j, x i * (x j - step i j) * second v i j := by
    have he : (∑ j, x i * (x j - step i j) * second v i j) =
        (∑ j, second v i j * x i * x j) - second v i i * x i := by
      have hr (j : Fin d) : x i * (x j - step i j) * second v i j =
          second v i j * x i * x j - if i = j then second v i j * x i else 0 := by
        simp only [step]
        split <;> ring
      simp only [hr, sum_sub_distrib, Fintype.sum_ite_eq]
    rw [he, first]
    ring
  rw [add_assoc, ← sum_add_distrib, sum_congr rfl (fun i _ => hrow i), sum_add_distrib]
  omega

end Newton

namespace Domain

variable (B : Domain σ d)

def doubled (f : (σ → ℤ) → ℤ) (m : ℕ) : Phase d :=
  ⟨0, B.length, m, Newton.second (B.read f), Newton.first (B.read f), 2 * B.read f 0⟩

theorem doubled_box (f : (σ → ℤ) → ℤ) (m : ℕ) : (B.doubled f m).box = B.cube := by
  simp [doubled, Phase.box, cube]

variable [Fintype σ] [DecidableEq σ]

theorem doubled_eval {f : (σ → ℤ) → ℤ} (hf : B.Quadratic f)
    {x : Fin d → ℤ} (hx : B.Inside x) (m : ℕ) :
    (B.doubled f m).eval x = 2 * f (B.point x) := by
  obtain ⟨p,hp,he⟩ := hf
  have h : Newton.error x (fun y => (B.read f y : ℚ)) = 0 := by
    rw [Newton.error_congr B hx (g := fun y => ECIdentity.Joint.evalInt (B.point y) p) ?_]
    · exact Newton.interpolate B x hp
    · intro y hy
      rw [read, if_pos hy]
      exact (he _ (B.point_mem.mpr hy)).symm
  exact (Newton.integer_formula (B.read f) x h).trans (by rw [read, if_pos hx])

end Domain
end ECSolve.Scalar
