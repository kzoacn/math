import ECSolve.Orbit

/-!
# Multiplication on a specialized net

Only the current argument and its double must be affine. This local version
of the division-polynomial calculation can therefore be used over a finite
field with relations between the input points. In the intended application
the projected subgroup has odd exponent.
-/

noncomputable section
namespace ECSolve.Frame
open ECIdentity ECIdentity.Division ECIdentity.Telescope WeierstrassCurve.Affine

variable {A K : Type*} [AddCommGroup A] [Field K] (F : Frame A K)

theorem netLaw : NetLaw F.W F.e where
  zero := F.origin
  one := F.one
  odd := F.odd
  ward u v w := by
    have h := F.law u v w 0
    simp only [add_zero] at h
    linear_combination h

theorem psi_double {v : A} (hv : F.W v ≠ 0) :
    F.W (2 • v) = psi F.curve (F.x v) (F.y v) 2 * F.W v ^ 4 := by
  unfold psi
  rw [two_nsmul,Nat.cast_ofNat, psi_two]
  exact F.twice _ hv

theorem e_ne_zero : F.e ≠ 0 := by
  intro h
  have ht := F.one
  rw [h,F.origin] at ht
  exact zero_ne_one ht

def C (b : ℕ) (v : A) := Division.regular F.curve F.W F.e 0 b v

theorem C_zero {v : A} (hv : F.W v = 0) {b : ℕ} (hb : Odd b) :
    F.C b v = b * F.X v ^ formalDegree b := regular_at_zero _ _ _ hb hv

theorem C_one (v : A) : F.C 1 v = 1 := by
  simp [C, regular, form, homogeneous, formalDegree]

variable [DecidableEq K] (reg : F.Regular) (sp : F.Spans) (long : Long F.base)

include reg sp long in
theorem tangent {v : A} (hv : F.W v ≠ 0) (hd : F.W (2 • v) ≠ 0) :
    ∃ m : K,
      m * psi F.curve (F.x v) (F.y v) 2 =
        3*(F.x v)^2 + 2*F.curve.a₂*F.x v + F.curve.a₄ - F.curve.a₁*F.y v ∧
      F.x (2 • v) = F.curve.addX (F.x v) (F.x v) m ∧
      F.y (2 • v) = F.curve.addY (F.x v) (F.x v) (F.y v) m := by
  have h : F.point reg (2 • v) = F.point reg v + F.point reg v := by
    rw [two_nsmul, F.point_add reg sp long]
  rw [F.point_affine reg hd, F.point_affine reg hv] at h
  have hy : F.y v ≠ F.curve.negY (F.x v) (F.y v) := by
    intro hy
    rw [Point.add_self_of_Y_eq hy] at h
    exact Point.some_ne_zero _ h
  rw [Point.add_self_of_Y_ne hy] at h
  refine ⟨_,?_,Point.some.inj h⟩
  have hz : psi F.curve (F.x v) (F.y v) 2 = F.y v - F.curve.negY (F.x v) (F.y v) := by
    unfold psi
    rw [Nat.cast_ofNat,psi_two,negY]
    ring
  rw [slope_of_Y_ne rfl hy,hz,div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]

include reg sp long in
theorem multiplication {v : A} (hv : F.W v ≠ 0) (hd : F.W (2 • v) ≠ 0) (n : ℕ) :
    F.W (n • v) = psi F.curve (F.x v) (F.y v) n * F.W v ^ (n ^ 2) := by
  refine multiplication_from_small F.netLaw (RingHom.id K) _ _ _ _ hv hd ?_ n
  intro b hb ht
  simp only [RingHom.id_apply]
  have he := F.psi_double hv
  have h := F.equation v hv
  obtain ⟨m,hm,hX,hY⟩ := F.tangent reg sp long hv hd
  rcases (show b = 2 ∨ b = 3 ∨ b = 4 by omega) with rfl|rfl|rfl
  · exact he
  · have hp := F.polar_affine (2 • v) v hd hv
    rw [show 2 • v + v = 3 • v by abel, show 2 • v - v = v by abel] at hp
    apply mul_right_cancel₀ hv
    rw [hp,he,hX,← psi_three_tangent h hm]
    ring
  · have hh := F.psi_double hd
    rw [show 2 • (2 • v) = 4 • v by abel, hX, hY, he] at hh
    rw [hh, ← psi_four_tangent h hm]
    ring

include reg sp long in
theorem mul_odd {v : A} (hd : F.W v ≠ 0 → F.W (2 • v) ≠ 0) {b : ℕ} (hb : Odd b) :
    F.W (b • v) = F.W v * F.C b v := by
  by_cases hv : F.W v = 0
  · rw [hv, zero_mul, F.kernel reg sp long, map_nsmul,
      (F.kernel reg sp long v).mp hv, smul_zero]
  have hn : numerator F.W F.e 0 v = F.x v * F.W v ^ 2 := by
    rw [numerator, zero_mul, zero_sub, x, X, div_mul_cancel₀ _ (pow_ne_zero 2 hv)]
  rw [F.multiplication reg sp long hv (hd hv), C, regular, hn, form_finite _ hb,
    psi, eval_psi_odd (F.equation v hv) hb, ← two_degree_add_one hb, pow_succ]
  ring

include reg sp long in
theorem no_double_zero {m : ℕ} (hm : Odd m) {v : A} (hk : F.W (m • v) = 0)
    (hv : F.W v ≠ 0) : F.W (2 • v) ≠ 0 := by
  intro h
  let π := F.hom reg sp long
  have h₂ : 2 • π v = 0 := by rw [← map_nsmul]; exact (F.kernel reg sp long _).mp h
  apply hv
  rw [F.kernel reg sp long,map_nsmul] at hk
  obtain ⟨k,rfl⟩ := hm
  rw [add_nsmul,one_nsmul, mul_nsmul, h₂, smul_zero, zero_add] at hk
  exact (F.kernel reg sp long _).mpr hk

end ECSolve.Frame
