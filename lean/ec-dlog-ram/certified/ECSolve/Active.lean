import ECSolve.Step

/-!
# Excluding a coset of identically zero entries

The Ward identity by itself permits degenerate extensions on larger index
groups. Generation by supported indices excludes them. The argument uses the
two possible ordinates on a fixed vertical line, in arbitrary characteristic.
-/

noncomputable section
namespace ECSolve.Frame
open WeierstrassCurve.Affine
variable {A K : Type*} [AddCommGroup A] [Field K] (F : Frame A K)

theorem active_zero : F.Active 0 := Or.inr (by simp [F.one])

theorem active_sub (v : A) : F.Active (v-F.e) ↔ F.Active v := by
  simpa using (F.active_add (v-F.e)).symm

theorem neighbors (v : A) (h : F.Active v) (hz : F.W v = 0) :
    F.W (v+F.e) ≠ 0 ∧ F.W (v-F.e) ≠ 0 := by
  have ht := (F.active_sub v).mpr h
  rw [Active, sub_add_cancel] at ht
  exact ⟨h.resolve_left (not_not.mpr hz), ht.resolve_right (not_not.mpr hz)⟩

theorem at_zero_X {v : A} (h : F.Active v) (hz : F.W v = 0) : F.X v ≠ 0 := by
  obtain ⟨hl,hr⟩ := F.neighbors v h hz
  exact neg_ne_zero.mpr (mul_ne_zero hl hr)

theorem active_neg {v : A} (h : F.Active v) : F.Active (-v) := by
  by_cases hv : F.W v = 0
  · right
    rw [show -v+F.e = -(v-F.e) by abel, F.odd]
    exact neg_ne_zero.mpr (F.neighbors v h hv).2
  left
  rw [F.odd]
  exact neg_ne_zero.mpr hv

theorem zero_sum_other {v w : A} (hv : F.W v ≠ 0) (hw : F.Active w)
    (hz : F.W (v+w) = 0) : F.W w ≠ 0 := by
  intro hh
  have t := F.polar v w
  rw [hz, hh] at t
  exact (mul_ne_zero (F.at_zero_X hw hh) (pow_ne_zero 2 hv)) (by linear_combination -t)

variable [DecidableEq K]

theorem same_of_zero_sum (reg : F.Regular) {v w : A} (hv : F.W v ≠ 0) (hw : F.Active w)
    (hz : F.W (v+w) = 0) : F.point reg w = F.point reg v ∨ F.point reg w = -F.point reg v := by
  have h := F.zero_sum_other hv hw hz
  have t := F.polar_affine v w hv h
  rw [hz, zero_mul, eq_comm] at t
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp t).resolve_right (pow_ne_zero 2 h))).resolve_right (pow_ne_zero 2 hv))
  rw [F.point_affine reg h, F.point_affine reg hv]
  exact Point.X_eq_iff.mp eq

private theorem triple_collision {G : Type*} [AddCommGroup G] (a b p : G) (hp : p ≠ 0)
    (hpp : p+p ≠ 0) (h₁ : a = b ∨ a = -b)
    (h₂ : a+p = b ∨ a+p = -b) (h₃ : a+p+p = b ∨ a+p+p = -b) : False := by
  have h : a+p ≠ a := fun he => hp (add_left_cancel (he.trans (add_zero a).symm))
  have g : a+p+p ≠ a+p := fun he => hp (add_left_cancel (he.trans (add_zero _).symm))
  have k : a+p+p ≠ a := fun he =>
    hpp (add_left_cancel ((add_assoc _ _ _).symm.trans (he.trans (add_zero a).symm)))
  grind

theorem active_add_left (reg : F.Regular) {v w : A}
    (hv : F.W v ≠ 0) (hw : F.Active w) : F.Active (v+w) := by
  by_contra hn
  have hn' := mt (F.active_add _).mp hn
  rw [Active, not_or, not_ne_iff, not_ne_iff] at hn hn'
  have hw' := (F.active_add _).mpr hw
  have hw'' := (F.active_add _).mpr hw'
  have h₁ := F.same_of_zero_sum reg hv hw hn.1
  have h₂ := F.same_of_zero_sum reg hv hw' (by rw [← add_assoc]; exact hn.2)
  have h₃ := F.same_of_zero_sum reg hv hw'' (by rw [← add_assoc, ← add_assoc]; exact hn'.2)
  rw [F.step reg w hw] at h₂
  rw [F.step reg _ hw', F.step reg _ hw] at h₃
  exact triple_collision _ _ _ F.base_ne_zero F.base_add_ne h₁ h₂ h₃

theorem active_sum (reg : F.Regular) {v w : A}
    (hv : F.Active v) (hw : F.Active w) : F.Active (v+w) := by
  rcases hv with h|h
  · exact F.active_add_left reg h hw
  rw [← F.active_add, add_right_comm v w]
  exact F.active_add_left reg h hw

def Spans : Prop := AddSubgroup.closure {v | F.W v ≠ 0} = ⊤

theorem all_active (reg : F.Regular) (sp : F.Spans) (v : A) : F.Active v := by
  have ht : v ∈ AddSubgroup.closure {v | F.W v ≠ 0} := by rw [sp]; trivial
  induction ht using AddSubgroup.closure_induction with
  | mem x hx => exact Or.inl hx
  | zero => exact F.active_zero
  | add _ _ _ _ h k => exact F.active_sum reg h k
  | neg _ _ h => exact F.active_neg h

theorem translate (reg : F.Regular) (sp : F.Spans) (v : A) (n : ℕ) :
    F.point reg (v+n • F.e) = F.point reg v + n • F.base := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc, F.step reg _ (F.all_active reg sp _), ih, succ_nsmul,
      add_assoc]

end ECSolve.Frame
