import ECIdentity.Telescope
import ECIdentity.Support

/-!
# Specialization and exact support on one finite cyclic orbit

This file combines the cleared determinant identity with order and prefix
statements. The geometric input consists of net identities over the generic
domain and the zero divisor after specialization. No complexity claim or
construction of the universal Weierstrass net is implicit here.
-/

namespace ECIdentity.Witness

open Finset ECIdentity.Telescope ECIdentity.Support

variable {A R S G : Type*} [AddCommGroup A] [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [AddCommGroup G]

/-- Uniform input to the abstract composition theorem. The subscript "n" in
the intended application counts increments. The annihilator is "a n". -/
structure Data (A R S G : Type*) [AddCommGroup A] [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [AddCommGroup G] where
  e : A
  W : A → R
  K : ℕ → A → R
  π : A →+ G
  σ : R →+* S
  a : ℕ → ℕ
  n : ℕ
  d : ℕ
  x : R
  c : ℕ → R
  law : NetLaw W e
  generic : ∀ V, V ≠ 0 → W V ≠ 0
  start : a 0 = 0
  mono : ∀ i < n, a i ≤ a (i+1)
  positive : 0 < a n
  nonzero_scalar : (a n : S) ≠ 0
  mul : ∀ k V, W (k • V) = W V * K k V
  regularZero : ∀ k, K k 0 = k
  locus : ∀ V, σ (W V) = 0 ↔ π V = 0
  kills : ∀ V, a n • π V = 0
  shift : π e ≠ 0
  shift2 : π e + π e ≠ 0
  regular : ∀ V, K (a n) V =
    homogeneous c d (x * W V ^ 2 - W (V + e) * W (V - e)) (W V ^ 2)
  lead : c d = a n

variable (L : Data A R S G)

def mass (V : A) : S :=
  weighted (L.σ ∘ L.W) L.e V L.a (fun k => L.σ (L.K k V)) L.n

/-- The integer index zero is covered directly: there is no cancellation
of the identically zero generic net entry. -/
theorem mass_zero :
    mass L 0 = (L.a L.n : S) * L.σ (L.W (L.e+L.e)) := by
  have steps : (∑ i ∈ range L.n, ((L.a (i+1)-L.a i : ℕ) : S)) = L.a L.n := by
    calc
      _ = ∑ i ∈ range L.n, ((L.a (i+1) : S)-(L.a i : S)) := by
        refine sum_congr rfl ?_
        intro i hi
        exact Nat.cast_sub (L.mono i (mem_range.mp hi))
      _ = _ := by rw [sum_range_sub (fun i => (L.a i : S)) L.n, L.start, Nat.cast_zero, sub_zero]
  simp only [mass, weighted, Function.comp_apply, smul_zero, zero_add,
    L.regularZero, map_natCast, L.law.one, map_one, one_pow, prod_const_one, mul_one]
  rw [← sum_mul, steps]

theorem mass_ne_zero (V : A) : mass L V ≠ 0 ↔ L.π V = 0 := by
  by_cases hv : V = 0
  · subst V
    have hh : L.σ (L.W (L.e+L.e)) ≠ 0 :=
      (L.locus _).not.mpr (by rw [map_add]; exact L.shift2)
    rw [mass_zero, map_zero]
    exact iff_of_true (mul_ne_zero L.nonzero_scalar hh) rfl
  · have lead : L.σ (L.c L.d) ≠ 0 := by
      rw [L.lead, map_natCast]
      exact L.nonzero_scalar
    exact support_iff L.law (L.generic V hv) L.start L.n L.mono
      (C := fun k => L.K k V) (fun k => L.mul k V) L.σ L.π L.locus
      (L.kills V) L.shift L.shift2 L.c L.d L.x (L.regular V) lead

/-- Q is represented by any index u. This includes zero. -/
theorem on_orbit (u : A) :
    Detects (L.π L.e) (L.π u) (fun i : ℕ => mass L (i • L.e - u)) := by
  intro i
  rw [mass_ne_zero, map_sub, map_nsmul, sub_eq_zero]

theorem membership (u : A) :
    (∑ i ∈ range (addOrderOf (L.π L.e)), mass L (i • L.e - u)) ≠ 0 ↔
      L.π u ∈ AddSubgroup.zmultiples (L.π L.e) :=
  full_period_subgroup_iff (on_orbit L u)
    (addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨L.a L.n, L.positive, L.kills L.e⟩))

theorem solution_boundary (u : A) (i : ℕ) (hi : i < addOrderOf (L.π L.e)) :
    ((∑ j ∈ range i, mass L (j • L.e - u)) = 0 ∧
     (∑ j ∈ range (i+1), mass L (j • L.e - u)) ≠ 0) ↔
      i • (L.π L.e) = L.π u :=
  prefix_boundary_iff (on_orbit L u) hi

theorem order_detection :
    let r := addOrderOf (L.π L.e)
    let k := Nat.clog 2 r
    let V := min (2 ^ k) (L.a L.n)
    (∀ j < k, (∑ i ∈ Icc 1 (min (2 ^ j) (L.a L.n)), mass L (i • L.e)) = 0) ∧
    (r ≤ V ∧ V < 2*r) ∧
    (∀ U ≤ V, (∑ i ∈ Icc 1 U, mass L (i • L.e)) ≠ 0 ↔ r ≤ U) := by
  have hw : Detects (L.π L.e) 0 (fun i : ℕ => mass L (i • L.e)) := by
    simpa using on_orbit L 0
  have h := first_doubling hw L.positive (L.kills L.e)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.2⟩

#print axioms mass_zero
#print axioms mass_ne_zero
#print axioms on_orbit
#print axioms membership
#print axioms solution_boundary
#print axioms order_detection

end ECIdentity.Witness
