/-
Adapted for Lean 4.30.0-rc2 from
https://github.com/kzoacn/math/blob/c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d/lean/dlog/DLog/Enumeration.lean
Copyright (c) 2026 Kaiyi Zhang. MIT license in DLog/License.lean.
-/
import DLog.License
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Enumeration of integer coefficient vectors in a bounded ball -/

namespace DLog.Enumeration

/-- A nonempty suffix starts at or above the cutoff. -/
def StartsAt (τ : ℝ) : List ℝ → Prop
  | [] => True
  | a :: _ => τ ≤ a

/-- The unit cutoff used in the normalized block argument. -/
abbrev FirstLarge := StartsAt 1

/-- Minkowski's inequality for every nonempty contiguous block of lengths.
The block consists of its first entry `a` and the following list `b`. -/
def SegmentBound (s : List ℝ) : Prop :=
  ∀ (left : List ℝ) (a : ℝ) (b right : List ℝ), s = left ++ a :: (b ++ right) →
    a ^ (b.length + 1) ≤ ((b.length : ℝ) + 1) ^ (((b.length : ℝ) + 1) / 2) * (a * b.prod)

/-- The cost contributed by short orthogonal lengths. -/
noncomputable def penalty (s : List ℝ) : ℝ := (s.map fun x => max 1 x⁻¹).prod

theorem penalty_append (s t : List ℝ) : penalty (s ++ t) = penalty s * penalty t := by
  simp [penalty]

theorem penalty_ge_one (s : List ℝ) : 1 ≤ penalty s := by
  apply List.one_le_prod
  simp

theorem SegmentBound.suffix {l s : List ℝ} (h : SegmentBound (l ++ s)) : SegmentBound s := by
  intro left a b right hs
  exact h (l ++ left) a b right (by simp only [hs, List.append_assoc])

private theorem sqrt_pow_eq (d : ℕ) :
    Real.sqrt d ^ d = (d : ℝ) ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ d)]
  congr 1
  ring

/-- Split at the longest prefix of lengths strictly below the cutoff. -/
theorem split_at_cutoff (τ : ℝ) (s : List ℝ) :
    ∃ b t : List ℝ, s = b ++ t ∧ (∀ x ∈ b, x < τ) ∧ StartsAt τ t := by
  induction s with
  | nil => exact ⟨[], [], rfl, by simp, trivial⟩
  | cons x s ih =>
    by_cases hx : x < τ
    · obtain ⟨b, t, rfl, hb, ht⟩ := ih
      exact ⟨x :: b, t, rfl, by simpa [hx] using hb, ht⟩
    · exact ⟨[], x :: s, rfl, by simp, le_of_not_gt hx⟩

private theorem block_bound {a : ℝ} {b : List ℝ} {D : ℕ}
    (ha : 1 ≤ a) (hp : ∀ x ∈ b, 0 < x) (hb : ∀ x ∈ b, x < 1)
    (hd : b.length + 1 ≤ D)
    (hm : a ^ (b.length + 1) ≤ ((b.length : ℝ) + 1) ^ (((b.length : ℝ) + 1) / 2) *
      (a * b.prod)) :
    penalty (a :: b) ≤ Real.sqrt D ^ (b.length + 1) := by
  have he : penalty (a :: b) = b.prod⁻¹ := by
    rw [penalty, List.map_cons, List.prod_cons, max_eq_left (inv_le_one_of_one_le₀ ha),
      one_mul, List.prod_inv]
    exact congrArg List.prod (List.map_congr_left fun x hx =>
      max_eq_right ((one_le_inv₀ (hp x hx)).2 (hb x hx).le))
  rw [he]
  apply le_trans _ (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
    (Nat.cast_le.mpr hd)) (b.length + 1))
  rw [inv_le_iff_one_le_mul₀ (List.prod_pos hp), sqrt_pow_eq, Nat.cast_add, Nat.cast_one]
  apply (mul_le_mul_iff_right₀ (lt_of_lt_of_le zero_lt_one ha)).mp
  calc
    a * 1 ≤ a * a ^ b.length := mul_le_mul_of_nonneg_left (one_le_pow₀ ha)
      (zero_le_one.trans ha)
    _ = a ^ (b.length + 1) := (pow_succ' _ _).symm
    _ ≤ _ := hm.trans_eq (by ring)

/-- Each induction step consumes a large entry and exactly the short run after it. -/
theorem penalty_le_sqrt_pow {s : List ℝ} {D : ℕ}
    (hp : ∀ x ∈ s, 0 < x) (hf : FirstLarge s) (hm : SegmentBound s) (hd : s.length ≤ D) :
    penalty s ≤ Real.sqrt D ^ s.length := by
  induction s using WellFounded.induction (measure List.length).wf with
  | h s ih =>
    cases s with
    | nil => simp [penalty]
    | cons a xs =>
      obtain ⟨b, t, rfl, hb, ht⟩ := split_at_cutoff 1 xs
      simp only [List.length_cons, List.length_append] at hd
      have h₁ : penalty (a :: b) ≤ Real.sqrt D ^ (b.length + 1) :=
        block_bound hf (fun x hx => hp x (by simp [hx])) hb (by omega) (hm [] a b t rfl)
      have h₂ : penalty t ≤ Real.sqrt D ^ t.length :=
        ih t (by change t.length < (a :: (b ++ t)).length; simp)
          (fun x hx => hp x (by simp [hx])) ht (SegmentBound.suffix (l := a :: b) hm)
          (by omega)
      change penalty ((a :: b) ++ t) ≤ Real.sqrt D ^ ((a :: b) ++ t).length
      rw [penalty_append, List.length_append, List.length_cons, pow_add]
      exact mul_le_mul h₁ h₂ (zero_le_one.trans (penalty_ge_one t)) (by positivity)

/-- The product bounding the number of choices, with parameter `2 * R` for radius `R`. -/
noncomputable def factors (θ : ℝ) (s : List ℝ) : ℝ :=
  (s.map fun x => 1 + θ / x).prod

theorem factors_ge_one {θ : ℝ} {s : List ℝ} (hθ : 0 ≤ θ) (hp : ∀ x ∈ s, 0 < x) :
    1 ≤ factors θ s := by
  apply List.one_le_prod
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact le_add_of_nonneg_right (div_nonneg hθ (hp x hx).le)

/-- Separate the uniform cost from the contribution of lengths shorter than `τ`. -/
theorem factors_scaled_le {θ τ : ℝ} {s : List ℝ} (hθ : 0 ≤ θ) (hτ : 0 < τ)
    (hs : ∀ x ∈ s, 0 < x) :
    factors θ s ≤ (1 + θ / τ) ^ s.length * (s.map fun x => max 1 (τ / x)).prod := by
  calc
    factors θ s ≤ (s.map fun x => (1 + θ / τ) * max 1 (τ / x)).prod := by
      apply List.prod_map_le_prod_map₀
      · intro x hx
        have := hs x hx
        positivity
      · intro x hx
        have hx' := hs x hx
        rw [add_mul, one_mul, show θ / x = θ / τ * (τ / x) by field_simp]
        exact add_le_add (le_max_left _ _)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    _ = _ := by rw [List.prod_map_mul, List.map_const', List.prod_replicate]

/-- Uniform scaling preserves the contiguous block hypothesis. -/
theorem SegmentBound.normalize {s : List ℝ} {τ : ℝ} (hm : SegmentBound s) (hτ : 0 < τ) :
    SegmentBound (s.map fun x => x / τ) := by
  intro left a b right he
  obtain ⟨l, t, rfl, rfl, ht⟩ := List.map_eq_append_iff.mp he
  obtain ⟨x, u, rfl, rfl, hu⟩ := List.map_eq_cons_iff.mp ht
  obtain ⟨m, r, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hu
  have hprod : (m.map fun y => y / τ).prod = m.prod / τ ^ m.length := by
    clear hm hu ht he
    induction m with
    | nil => simp
    | cons y m ih =>
      rw [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ', List.prod_cons,
        div_mul_div_comm]
  rw [List.length_map, hprod, div_pow, div_mul_div_comm, ← pow_succ', ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hm l x m r rfl) (by positivity)

theorem normalized_penalty_le {τ : ℝ} {s : List ℝ} {D : ℕ}
    (hτ : 0 < τ) (hs : ∀ x ∈ s, 0 < x) (hf : StartsAt τ s) (hm : SegmentBound s)
    (hd : s.length ≤ D) :
    (s.map fun x => max 1 (τ / x)).prod ≤ Real.sqrt D ^ s.length := by
  have hpos : ∀ y ∈ s.map (fun x => x / τ), 0 < y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact div_pos (hs x hx) hτ
  have hfirst : FirstLarge (s.map fun x => x / τ) := by
    cases s with
    | nil => trivial
    | cons x xs => exact (one_le_div hτ).mpr hf
  simpa [penalty, List.map_map, Function.comp_def, inv_div] using
    penalty_le_sqrt_pow hpos hfirst (hm.normalize hτ) (D := D) (by simpa using hd)

/-- The queue of lengths is in traversal order. `z` holds the already fixed coefficients.
A visit includes the current node, even when it has no children. -/
def visits (choices : List ℤ → Finset ℤ) : List ℝ → List ℤ → ℕ
  | [], _ => 1
  | _ :: t, z => 1 + ∑ i ∈ choices z, visits choices t (i :: z)

/-- The excess `E` is the squared norm already spent minus the squared radius.
Each unvisited coordinate has its own length and each reachable node its own center. -/
def InBall (choices : List ℤ → Finset ℤ) : List ℝ → List ℤ → ℝ → Prop
  | [], _, E => E ≤ 0
  | h :: t, z, E => E ≤ 0 ∧ ∃ c : ℝ, ∀ i ∈ choices z,
      InBall choices t (i :: z) ((h * ((i : ℝ) - c)) ^ 2 + E)

/-- One unrestricted integer coefficient per length, in enumeration order. -/
def Coeff : List ℝ → Type
  | [] => Unit
  | _ :: t => ℤ × Coeff t

/-- Squared norm in shifted triangular coordinates. The center at a node may
depend on all previously assigned integer coefficients. -/
noncomputable def energy (center : List ℤ → ℝ) : (s : List ℝ) → List ℤ → Coeff s → ℝ
  | [], _, _ => 0
  | h :: t, z, (i, p) => (h * ((i : ℝ) - center z)) ^ 2 + energy center t (i :: z) p

end DLog.Enumeration
