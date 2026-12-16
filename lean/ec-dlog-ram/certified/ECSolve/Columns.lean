import ECSolve.Division
import ECSolve.Section
import ECIdentity.Pullback

/-!
# Reindexing a marked elliptic net

The normalization at a finite family of columns divides only by fixed units.
It preserves the full four-argument identity, including at variable indices
where the net vanishes. Keeping one column equal to the original anchor
preserves all steps on that line and hence all three curve coefficients.
The affine orbit on the new lattice is the composite of the old orbit with
the column matrix.
-/

noncomputable section

namespace ECSolve.Columns

open ECIdentity ECIdentity.Pullback ECIdentity.Uniqueness Finset

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [AddCommGroup A]

section Ring

variable {R : Type*} [CommRing R] {W : A → R} {t : ι → A}

/-- The three Ward monomials use the same total exponent on every fixed unit. -/
theorem exponent_cycle (p q r s : ι → ℤ) :
    exponent (p+q+s) + exponent (p-q) + exponent (r+s) + exponent r =
    exponent (q+r+s) + exponent (q-r) + exponent (p+s) + exponent p := by
  funext a
  cases a with
  | inl i =>
    simp only [Pi.add_apply, exponent, Sum.elim_inl, Scales.A, Pi.sub_apply,
      sum_add_distrib, sum_sub_distrib]
    ring
  | inr ij =>
    simp only [Pi.add_apply, exponent, Sum.elim_inr, Scales.B, Pi.sub_apply]
    split <;> ring

theorem J_cycle (b : Bases W t) (p q r s : ι → ℤ) :
    (b.J (p+q+s) : R) * (b.J (p-q) : R) * (b.J (r+s) : R) * (b.J r : R) =
    (b.J (q+r+s) : R) * (b.J (q-r) : R) * (b.J (p+s) : R) * (b.J p : R) := by
  simpa only [evaluate_add, evaluate_exponent] using
    congrArg (evaluate b.value) (exponent_cycle p q r s)

private theorem ward_term (b : Bases W t) (p q r s : ι → ℤ) :
    W (matrix t p + matrix t q + matrix t s) * W (matrix t p - matrix t q) *
        W (matrix t r + matrix t s) * W (matrix t r) =
    ((b.J (p+q+s) : R) * (b.J (p-q) : R) * (b.J (r+s) : R) * (b.J r : R)) *
      (induced b (p+q+s) * induced b (p-q) * induced b (r+s) * induced b r) := by
  simp only [← map_add, ← map_sub, canonical_pullback b]
  ac_rfl

theorem fullIdentity (b : Bases W t) (h : FullIdentity W) : FullIdentity (induced b) := by
  intro p q r s
  have hh := h (matrix t p) (matrix t q) (matrix t r) (matrix t s)
  rw [ward_term b, ward_term b, ward_term b, ← J_cycle b q r p s, ← J_cycle b p q r s,
    ← mul_add, ← mul_add] at hh
  have hu := (((b.J (p+q+s)).isUnit.mul (b.J (p-q)).isUnit).mul
    (b.J (r+s)).isUnit).mul (b.J r).isUnit
  exact hu.mul_left_cancel (hh.trans (mul_zero _).symm)

theorem pair (b : Bases W t) {i j : ι} (hij : i ≠ j) :
    induced b (basis i + basis j) = 1 := by
  rcases lt_or_gt_of_ne hij with h|h
  · exact induced_basis_add b h
  rw [add_comm, induced_basis_add b h]

/-- If the column already has value one, normalization fixes its nonnegative multiples. -/
theorem multiples (b : Bases W t) {r : ι} (hr : W (t r) = 1) (n : ℕ) :
    induced b (n • basis r) = W (n • t r) := by
  have hx : b.x r = 1 := Units.val_inj.mp ((b.single r).trans hr)
  rw [induced_apply, map_nsmul, matrix_basis, b.J_nsmul, b.J_basis, hx, one_pow,
    inv_one, Units.val_one, mul_one]

variable (F : Frame A R) (b : Bases F.W t) {r : ι} (hr : t r = F.e)

def frame : Frame (ι → ℤ) R where
  W := induced b
  e := basis r
  a := F.a
  r := F.r
  s := F.s
  ha := F.ha
  hs := F.hs
  law := fullIdentity b F.law
  origin := by rw [induced_apply, map_zero, F.origin, zero_mul]
  odd u := by rw [induced_apply, induced_apply, b.J_neg, map_neg, F.odd, neg_mul]
  one := induced_basis b r
  two := by
    have h := multiples b (hr.symm ▸ F.one : F.W (t r) = 1) 2
    rw [hr, two_nsmul, two_nsmul, F.two] at h
    exact h
  three := by
    have h := multiples b (hr.symm ▸ F.one : F.W (t r) = 1) 3
    rw [hr, show (3:ℕ) = 2+1 by rfl, succ_nsmul, two_nsmul, succ_nsmul, two_nsmul,
      F.three] at h
    exact h
  four := by
    have h := multiples b (hr.symm ▸ F.one : F.W (t r) = 1) 4
    rw [hr, show (4:ℕ) = 2+1+1 by rfl, succ_nsmul, succ_nsmul, two_nsmul,
      succ_nsmul, succ_nsmul, two_nsmul, F.four] at h
    exact h

theorem curve_eq : (frame F b hr).curve = F.curve := rfl

theorem W_eq (v : ι → ℤ) :
    F.W (matrix t v) = (b.J v : R) * (frame F b hr).W v :=
  canonical_pullback b v

theorem X_eq (v : ι → ℤ) :
    F.X (matrix t v) = (b.J v : R)^2 * (frame F b hr).X v := by
  have h := X_pullback b (canonical_pullback b) (hr.symm ▸ F.one : F.W (t r) = 1) 0 v
  rw [hr, Pullback.X, Pullback.X, zero_mul, zero_mul, zero_sub, zero_sub] at h
  exact h

include hr in
theorem J_cubic (v : ι → ℤ) :
    (b.J (v + basis r + basis r) : R) * (b.J (v - basis r) : R)^2 = (b.J v : R)^3 := by
  have hone : F.W (t r) = 1 := by rw [hr, F.one]
  have h := b.J_pair (v + basis r) hone
  rw [add_sub_cancel_right] at h
  apply (b.J v).isUnit.mul_right_cancel
  rw [mul_right_comm, h, ← mul_pow, b.J_pair v hone]
  ring

theorem Y_eq (v : ι → ℤ) :
    F.Y (matrix t v) = (b.J v : R)^3 * (frame F b hr).Y v := by
  have he : matrix t (basis r) = F.e := (matrix_basis _ _).trans hr
  rw [Frame.Y, Frame.Y, ← he, ← map_add, ← map_add, ← map_sub, W_eq F b hr, W_eq F b hr,
    mul_pow, mul_mul_mul_comm, J_cubic F b hr]
  rfl

omit [Fintype ι] in
theorem axis_eq (i : ι) : axis i = basis i := by
  funext j
  simp [axis, Pi.single_apply, basis]

theorem single_axis (i : ι) : (frame F b hr).W (axis i) = 1 := by
  rw [axis_eq]
  exact induced_basis b i

theorem pair_axis {i j : ι} (hij : i ≠ j) : (frame F b hr).W (axis i + axis j) = 1 := by
  rw [axis_eq, axis_eq]
  exact pair b hij

end Ring

section Field

variable {K : Type*} [Field K] {t : ι → A}
  (F : Frame A K) (b : Bases F.W t) {r : ι} (hr : t r = F.e)

theorem e_eq : (frame F b hr).e = axis r := (axis_eq _).symm

theorem matrix_axis (t : ι → A) (i : ι) : matrix t (axis i) = t i := by
  rw [axis_eq, matrix_basis]

theorem normalized (v : ι → ℤ) :
    (frame F b hr).W v = F.W (matrix t v) / (b.J v : K) := by
  rw [W_eq F b hr, mul_div_cancel_left₀ _ (b.J v).ne_zero]

theorem zero_iff (v : ι → ℤ) : (frame F b hr).W v = 0 ↔ F.W (matrix t v) = 0 :=
  induced_zero_iff _ _

theorem x_eq (v : ι → ℤ) : (frame F b hr).x v = F.x (matrix t v) := by
  rw [Frame.x, Frame.x, X_eq F b hr, W_eq F b hr, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 (b.J v).ne_zero)]

theorem y_eq (v : ι → ℤ) : (frame F b hr).y v = F.y (matrix t v) := by
  rw [Frame.y, Frame.y, Y_eq F b hr, W_eq F b hr, mul_pow, mul_left_comm F.a,
    mul_div_mul_left _ _ (pow_ne_zero 3 (b.J v).ne_zero)]
  rfl

theorem C_eq {n : ℕ} (hn : Odd n) (v : ι → ℤ) :
    F.C n (matrix t v) = (b.J v : K)^(n^2-1) * (frame F b hr).C n v := by
  have h := regular_pullback b (canonical_pullback b) (hr.symm ▸ F.one : F.W (t r) = 1)
    0 (fun m => (F.curve.preΨ' m).coeff) hn v
  rw [hr] at h
  exact h

theorem abscissa (i : ι) : (frame F b hr).X (axis i) = F.x (t i) := by
  have h := x_eq F b hr (axis i)
  rw [matrix_axis, Frame.x, single_axis, one_pow, div_one] at h
  exact h

theorem ordinate (i : ι) : (frame F b hr).Y (axis i) = F.a * F.y (t i) := by
  have h := y_eq F b hr (axis i)
  rw [matrix_axis, Frame.y, single_axis, one_pow, mul_one] at h
  rw [← h]
  exact (mul_div_cancel₀ _ F.ha).symm

/-- The anchor has its own normalization. Every other column supplies a mark. -/
theorem mark {i : ι} (hi : i ≠ r) : (frame F b hr).Mark (axis i) (F.x (t i)) (F.y (t i)) :=
  ⟨single_axis _ _ _ _, by rw [e_eq]; exact pair_axis _ _ _ hi,
    abscissa _ _ _ _, ordinate _ _ _ _⟩

theorem spans : (frame F b hr).Spans := by
  unfold Frame.Spans
  apply top_unique
  rw [← axes_generate (ι := ι)]
  apply AddSubgroup.closure_mono
  rintro _ ⟨i,rfl⟩
  exact ne_of_eq_of_ne (single_axis F b hr i) one_ne_zero

variable (reg : F.Regular)

include reg in
theorem regular : (frame F b hr).Regular := by
  intro v hv
  rw [curve_eq, x_eq, y_eq]
  exact reg _ (mt (zero_iff F b hr v).mpr hv)

variable [DecidableEq K]

theorem point_eq (v : ι → ℤ) :
    (frame F b hr).point (regular F b hr reg) v = F.point reg (matrix t v) := by
  by_cases hv : (frame F b hr).W v = 0
  · rw [Frame.point_zero _ _ hv, F.point_zero reg ((zero_iff F b hr v).mp hv)]
    rfl
  rw [Frame.point_affine _ _ hv, F.point_affine reg (mt (zero_iff F b hr v).mpr hv)]
  erw [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨x_eq F b hr v, y_eq F b hr v⟩

variable (sp : F.Spans) (long : Long F.base)

theorem hom_eq :
    (frame F b hr).hom (regular F b hr reg) (spans F b hr) long =
      (F.hom reg sp long).comp (matrix t) := by
  apply AddMonoidHom.ext
  intro v
  exact point_eq F b hr reg v

theorem hom_axis (i : ι) :
    (frame F b hr).hom (regular F b hr reg) (spans F b hr) long (axis i) =
      F.hom reg sp long (t i) := by
  rw [hom_eq F b hr reg sp long]
  exact congrArg (F.hom reg sp long) (matrix_axis t i)

omit [Fintype ι] [DecidableEq K] in
theorem axis_supported (b : Bases F.W t) (i : ι) :
    F.W (t i) ≠ 0 := by
  rw [← b.single]
  exact (b.x i).ne_zero

omit [Fintype ι] in
theorem column_point (i : ι) :
    F.hom reg sp long (t i) =
      WeierstrassCurve.Affine.Point.some (F.x (t i)) (F.y (t i))
        (reg (t i) (axis_supported F b i)) :=
  F.point_affine reg (axis_supported F b i)

end Field

section Separated

variable {K G : Type*} [Field K] [AddCommGroup G] {t : ι → A}
    (F : Frame A K) (π : A →+ G) (hk : ∀ u, F.W u = 0 ↔ π u = 0)
    (hs : Digits.Separated univ (π ∘ t))

def bases : Bases F.W t :=
  basesOfSeparated F.W t π (fun u hu => isUnit_iff_ne_zero.mpr (mt (hk u).mp hu)) hs

theorem anchor_x : F.x F.e = 0 := by
  simp [Frame.x, Frame.X, F.origin]

theorem anchor_y : F.y F.e = 0 := by
  simp [Frame.y, Frame.Y, F.origin]

omit [LinearOrder ι] in
include hk hs in
theorem x_injective : Function.Injective (fun i => F.x (t i)) := by
  have hn (i : ι) : F.W (t i) ≠ 0 := mt (hk _).mp (hs.1 i (mem_univ _))
  intro i j he
  by_contra hij
  obtain ⟨hd,ha⟩ := hs.2 i (mem_univ _) j (mem_univ _) hij
  have hz := F.polar_affine (t i) (t j) (hn i) (hn j)
  rw [show F.x (t i) = F.x (t j) from he, sub_self, zero_mul, zero_mul] at hz
  rcases mul_eq_zero.mp hz with h|h
  · apply ha
    rw [hk, map_add, ← eq_neg_iff_add_eq_zero] at h
    exact h
  · apply hd
    rw [hk, map_sub, sub_eq_zero] at h
    exact h

omit [LinearOrder ι] in
include hk hs in
theorem x_nonzero {r i : ι} (hr : t r = F.e) (hi : i ≠ r) : F.x (t i) ≠ 0 := by
  intro hx
  apply hi
  apply x_injective F π hk hs
  change F.x (t i) = F.x (t r)
  rw [hr, anchor_x, hx]

omit [LinearOrder ι] in
include hk hs in
theorem derivative_ne (i : ι) (hi : π (t i) ≠ -π (t i)) :
    2 * F.y (t i) + F.r * F.x (t i) + F.a ≠ 0 := by
  have hn : F.W (t i) ≠ 0 := mt (hk _).mp (hs.1 i (mem_univ _))
  have h : F.W (t i + t i) ≠ 0 := by
    rw [ne_eq, hk, map_add, ← eq_neg_iff_add_eq_zero]
    exact hi
  rw [F.twice _ hn] at h
  exact left_ne_zero_of_mul h

omit [LinearOrder ι] in
include hk hs in
theorem derivative_of_odd {m : ℕ} (hm : Odd m) (hkill : ∀ i, m • π (t i) = 0) (i : ι) :
    2 * F.y (t i) + F.r * F.x (t i) + F.a ≠ 0 :=
  derivative_ne F π hk hs i (Digits.odd_not_self_neg (hs.1 i (mem_univ _)) hm (hkill i))

end Separated

end ECSolve.Columns
