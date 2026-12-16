import ECIdentity.Boxes
import ECIdentity.Scales
import ECIdentity.Telescope
import ECIdentity.Uniqueness
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Multiplicative theta addition on the formal Tate curve

All core identities are finite. Work over an arbitrary commutative ring
with a parameter satisfying `t^(M+1) = 0`. The secant identity with the
Tate X-coordinate is obtained by comparing a coefficient after adjoining
one formal variable. The diagonal is obtained by a second application
of this argument. The resulting theta expression satisfies the Ward
relation in arbitrary rank without hypotheses on the numerator.

Taking all finite cuts yields explicit formal series and the generic
comparison theorem `series_comparison`. It still takes the properties
of the independent candidate as hypotheses. No proof of the Weierstrass
equation, confluent determinant formula or complexity estimate is asserted here.
-/

namespace ECIdentity.TateAddition

open Finset ECIdentity.Boxes

variable {R : Type*} [CommRing R]

/-! ## Rank two polarization by a change of integer indices -/

def th (M : ℕ) (t : R) (z : Rˣ) : R := theta M t z 1

def polar (M : ℕ) (t : R) (x y : Rˣ) : R :=
  (y:R) * th M t (x*y) * th M t (x/y)

private lemma zp_mul (x y : Rˣ) (l : ℤ) :
    zp (x*y) l = zp x l * zp y l := by
  simp [zp, mul_zpow]

private lemma zp_div (x y : Rˣ) (l : ℤ) :
    zp (x/y) l = zp x l * zp y (-l) := by
  rw [zp, div_zpow, div_eq_mul_inv, Units.val_mul, zp, zp, zpow_neg]

def shiftPolar (M : ℕ) (t : R) (s x y : Rˣ) : R :=
  (y:R) * th M t (x*y*s) * th M t (x/y)

private def summand (t : R) (s x y : Rˣ) (p : ℤ × ℤ) : R :=
  B t p.1 * B t p.2 * zp x (p.1+p.2) * zp y (p.1-p.2+1) * zp s p.1

private def sq (M : ℕ) := spanIdx M ×ˢ spanIdx M

private lemma expand_polar (M : ℕ) (t : R) (s x y : Rˣ) :
    shiftPolar M t s x y = ∑ p ∈ sq M, summand t s x y p := by
  simp only [shiftPolar, th, theta, Nat.cast_one, one_mul, sq, sum_product]
  rw [mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro j _
  simp only [summand, sub_eq_add_neg, zp_add, zp_mul, zp_div]
  rw [show zp y 1 = (y:R) by simp [zp]]
  ring

private lemma even_nonneg (a : ℤ) : 0 ≤ a*(a-1) := by
  by_cases h : a ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  exact mul_nonneg (by omega) (by omega)

private lemma even_prod (a : ℤ) : ∃ k : ℕ, a*(a-1) = 2*(k:ℤ) := by
  have h : a*(a-1) % 2 = 0 := by
    rw [Int.mul_emod]
    have h' : (a-1) % 2 = 0 ∨ a % 2 = 0 := by omega
    rcases h' with h'|h' <;> rw [h'] <;> simp
  have hp := even_nonneg a
  exact ⟨(a*(a-1)).toNat / 2, by omega⟩

private lemma exp_pair (m n : ℤ) :
    ((m+n)*(m+n-1)).toNat / 2 + ((m-n)*(m-n-1)).toNat / 2 =
    (m*(m-1)).toNat + (n*n).toNat := by
  have he : (m+n)*(m+n-1) + (m-n)*(m-n-1) = 2 * (m*(m-1) + n*n) := by ring
  have h₁ := even_nonneg m
  have h₂ : 0 ≤ n*n := mul_self_nonneg n
  obtain ⟨a,ha⟩ := even_prod (m+n)
  obtain ⟨b,hb⟩ := even_prod (m-n)
  omega

private lemma B_pair (t : R) (m n : ℤ) :
    B t (m+n) * B t (m-n) = t^(m*(m-1)).toNat * t^(n*n).toNat := by
  rw [B_quadratic, B_quadratic, mul_mul_mul_comm, ← zp_add, ← pow_add, exp_pair,
    pow_add]
  have h : Even (m+n+(m-n)) := ⟨m, by omega⟩
  rw [zp, h.neg_one_zpow, Units.val_one, one_mul]

/-- Even and odd factors in the rank two expression. Under
`(i,j) = (m+n,m-n)` the exponent of t becomes `m(m-1)+n²`.
The complementary parity is the involution `j ↦ 1-j`. -/
def g (t : R) (x : Rˣ) (m : ℤ) := t^(m*(m-1)).toNat * zp x (2*m)
def h (t : R) (x : Rˣ) (n : ℤ) := t^(n*n).toNat * zp x (2*n+1)

def G (M : ℕ) (t : R) (x : Rˣ) := ∑ m ∈ spanIdx M, g t x m
def H (M : ℕ) (t : R) (x : Rˣ) := ∑ n ∈ spanIdx M, h t x n

def shiftG (M : ℕ) (t : R) (s x : Rˣ) := ∑ m ∈ spanIdx M, g t x m * zp s m
def shiftH (M : ℕ) (t : R) (s x : Rˣ) := ∑ n ∈ spanIdx M, h t x n * zp s n

private lemma diag_summand (t : R) (s x y : Rˣ) (m n : ℤ) :
    summand t s x y (m+n,m-n) = g t x m * zp s m * (h t y n * zp s n) := by
  simp only [summand, B_pair, g, h, show m+n+(m-n) = 2*m by omega,
    show m+n-(m-n)+1 = 2*n+1 by omega, zp_add]
  ring

private lemma even_sum {M : ℕ} {t : R} (ht : t^(M+1) = 0) (s x y : Rˣ) :
    ∑ p ∈ sq M with (p.1+p.2)%2 = 0, summand t s x y p = shiftG M t s x * shiftH M t s y := by
  let F (p : ℤ × ℤ) := (p.1+p.2,p.1-p.2)
  let D (p : ℤ × ℤ) := ((p.1+p.2)/2,(p.1-p.2)/2)
  let good := (sq M).filter (fun p => F p ∈ sq M)
  have htrim : ∑ p ∈ good, summand t s x y (F p) =
      ∑ p ∈ sq M, summand t s x y (F p) := by
    apply sum_subset (filter_subset _ _)
    intro p hp hn
    have hbad : F p ∉ sq M := fun h' => hn (mem_filter.mpr ⟨hp,h'⟩)
    simp only [sq, spanIdx, mem_product, mem_Icc] at hbad
    by_cases hx : (F p).1 < -(M:ℤ) ∨ (M+1:ℤ) < (F p).1
    · simp only [summand, B_outside ht _ hx, zero_mul]
    · have hy : (F p).2 < -(M:ℤ) ∨ (M+1:ℤ) < (F p).2 := by omega
      simp only [summand, B_outside ht _ hy, mul_zero, zero_mul]
  have hpair : ∑ p ∈ sq M, summand t s x y (F p) = shiftG M t s x * shiftH M t s y := by
    rw [shiftG, shiftH, sum_mul_sum, sq, sum_product]
    simp only [F, diag_summand]
  rw [← hpair, ← htrim]
  symm
  refine sum_bij' (fun p _ => F p) (fun q _ => D q) ?_ ?_ ?_ ?_ (by intros; rfl)
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).2, by unfold F; simp only; omega⟩
  · rintro ⟨i,j⟩ hp
    simp only [sq, mem_filter, mem_product, spanIdx, mem_Icc] at hp
    simp only [good, sq, mem_filter, mem_product, spanIdx, mem_Icc, F, D]
    omega
  · rintro ⟨m,n⟩ _
    simp only [D, F, Prod.mk.injEq]
    omega
  · rintro ⟨i,j⟩ hp
    simp only [mem_filter] at hp
    simp only [D, F, Prod.mk.injEq]
    omega

private lemma odd_sum (M : ℕ) (t : R) (s x y : Rˣ) :
    ∑ p ∈ sq M with ¬ (p.1+p.2)%2 = 0, summand t s x y p =
    -(∑ p ∈ sq M with (p.1+p.2)%2 = 0, summand t s y x p) := by
  let flip (p : ℤ × ℤ) := (p.1,1-p.2)
  rw [← sum_neg_distrib]
  refine sum_bij' (fun p _ => flip p) (fun q _ => flip q) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [sq, mem_filter, mem_product, spanIdx, mem_Icc, flip] at hp ⊢
    omega
  · intro p hp
    simp only [sq, mem_filter, mem_product, spanIdx, mem_Icc, flip] at hp ⊢
    omega
  · intro p _
    simp only [flip, sub_sub_cancel]
  · intro p _
    simp only [flip, sub_sub_cancel]
  · rintro ⟨i,j⟩ _
    simp only [summand, flip, B_reflect,
      show i+(1-j) = i-j+1 by omega, show i-(1-j)+1 = i+j by omega]
    ring

/-- The alternating kernel has rank at most two, also in characteristic two. -/
theorem shifted_polarization {M : ℕ} {t : R} (ht : t^(M+1) = 0) (s x y : Rˣ) :
    shiftPolar M t s x y = shiftG M t s x * shiftH M t s y - shiftG M t s y * shiftH M t s x := by
  rw [expand_polar, ← sum_filter_add_sum_filter_not (sq M) (fun p => (p.1+p.2)%2 = 0),
      odd_sum, even_sum ht, even_sum ht, sub_eq_add_neg]

/-- Riemann addition in multiplicative coordinates. -/
theorem shifted_riemann {M : ℕ} {t : R} (ht : t^(M+1) = 0) (s x y u v : Rˣ) :
    shiftPolar M t s x y * shiftPolar M t s u v =
      shiftPolar M t s x u * shiftPolar M t s y v - shiftPolar M t s x v * shiftPolar M t s y u := by
  simp only [shifted_polarization ht]
  ring

theorem polarization {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x y : Rˣ) :
    polar M t x y = G M t x * H M t y - G M t y * H M t x := by
  simpa only [shiftPolar, shiftG, shiftH, zp_one, mul_one, polar, G, H] using
    shifted_polarization ht 1 x y

/-- Riemann addition in multiplicative coordinates. -/
theorem riemann {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x y u v : Rˣ) :
    polar M t x y * polar M t u v =
      polar M t x u * polar M t y v - polar M t x v * polar M t y u := by
  simp only [polarization ht]
  ring

lemma shifted_cycle {M : ℕ} {t : R} (ht : t^(M+1) = 0) (s x y z : Rˣ) :
    shiftPolar M t s x y * th M t (z*s) * th M t z +
      shiftPolar M t s y z * th M t (x*s) * th M t x +
      shiftPolar M t s z x * th M t (y*s) * th M t y = 0 := by
  have he (u : Rˣ) : shiftPolar M t s u 1 = th M t (u*s) * th M t u := by
    simp [shiftPolar]
  have ha : shiftPolar M t s x z = -shiftPolar M t s z x := by
    rw [shifted_polarization ht, shifted_polarization ht]
    ring
  have h := shifted_riemann ht s x y z 1
  rw [he, he, he, ha] at h
  linear_combination h

/-! ## First variation in the symmetric parameter `w=(v-1)^2/v` -/

def delta (v : Rˣ) : R := (v:R) + (↑v⁻¹:R) - 2

lemma delta_eq (v : Rˣ) : delta v = ((v:R)-1)^2 * (↑v⁻¹:R) := by
  rw [delta]
  calc
    _ = ((v:R)*(↑v⁻¹:R))*((v:R)-2) + (↑v⁻¹:R) := by rw [Units.mul_inv]; ring
    _ = _ := by ring

private def Jet (w f a b : R) := ∃ e, f = a - w*b + w^2*e

private lemma jet_mul {w f g a b c d : R} (hf : Jet w f a b) (hg : Jet w g c d) :
    Jet w (f*g) (a*c) (a*d+b*c) := by
  rcases hf with ⟨e,rfl⟩
  rcases hg with ⟨h,rfl⟩
  exact ⟨b*d + e*c + h*a - w*(b*h+d*e) + w^2*e*h, by ring⟩

private lemma jet_prod {w f g a c b d : R} (hf : Jet w f (a^2) (a^2*b))
    (hg : Jet w g (c^2) (c^2*d)) : Jet w (f*g) ((a*c)^2) ((a*c)^2*(b+d)) := by
  have h := jet_mul hf hg
  rw [show (a*c)^2 = a^2*c^2 by ring,
      show a^2*c^2*(b+d) = a^2*(c^2*d)+a^2*b*c^2 by ring]
  exact h

def packet (M : ℕ) (u : R) : R := ∑ k ∈ range (M+1), (k:R) * u^k

private lemma packet_finite (M : ℕ) (u : R) :
    (1-u)^2 * packet M u = u-(M+1:R)*u^(M+1)+(M:R)*u^(M+2) := by
  induction M with
  | zero => simp [packet]
  | succ M ih =>
    rw [packet, sum_range_succ, ← packet, mul_add, ih, Nat.cast_succ]
    rw [show M+1+2 = M+2+1 by omega, pow_succ u (M+2),
        show M+2 = M+1+1 by omega, pow_succ u (M+1)]
    ring

lemma packet_exact {M : ℕ} {u : R} (hu : u^(M+1) = 0) :
    (1-u)^2 * packet M u = u := by
  rw [packet_finite, show M+2 = M+1+1 by omega, pow_succ u (M+1), hu]
  ring

private lemma linear_pair (v : Rˣ) (u : R) :
    (1-u*(v:R)) * (1-u*(↑v⁻¹:R)) = (1-u)^2 - delta v*u := by
  rw [delta]
  calc
    _ = 1-u*((v:R)+(↑v⁻¹:R))+u^2*((v:R)*(↑v⁻¹:R)) := by ring
    _ = _ := by rw [Units.mul_inv]; ring

def ell (M : ℕ) (t x : R) (r : ℕ) : R :=
  ∑ i ∈ range r, packet M (t^(i+1)*x)

private lemma jet_shifted {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (x : R) (v : Rˣ) (r : ℕ) :
    Jet (delta v) (shiftedEuler t (x*(v:R)) r * shiftedEuler t (x*(↑v⁻¹:R)) r)
      (shiftedEuler t x r ^ 2) (shiftedEuler t x r ^ 2 * ell M t x r) := by
  induction r with
  | zero =>
    exact ⟨0, by simp [shiftedEuler, ell]⟩
  | succ n ih =>
    have hn : (t^(n+1)*x)^(M+1) = 0 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, ht, zero_pow (by omega), zero_mul]
    have hpair : Jet (delta v) ((1-(t^(n+1)*x)*(v:R)) * (1-(t^(n+1)*x)*(↑v⁻¹:R)))
        ((1-t^(n+1)*x)^2) ((1-t^(n+1)*x)^2 * packet M (t^(n+1)*x)) :=
      ⟨0, by rw [linear_pair, packet_exact hn, mul_zero, add_zero]⟩
    rw [shiftedEuler_succ, shiftedEuler_succ, shiftedEuler_succ,
        mul_mul_mul_comm, ell, sum_range_succ, ← ell, ← mul_assoc (t^(n+1)),
        ← mul_assoc (t^(n+1)) x]
    exact jet_prod ih hpair

def reg (M : ℕ) (t : R) (x : Rˣ) := geomTheta M t x 1

def seriesPart (M : ℕ) (t : R) (x : Rˣ) :=
  ell M t (↑x⁻¹:R) M + ell M t (x:R) M

lemma th_eq (M : ℕ) (t : R) (x : Rˣ) :
    th M t x = (1-(x:R)) * reg M t x := (geomTheta_cancel M t x 1).symm

lemma reg_eq {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x : Rˣ) :
    reg M t x =
      shiftedEuler t (↑x⁻¹:R) M * shiftedEuler t (x:R) M * euler t M := by
  rw [reg, jacobi_regular ht, zp, zpow_neg_one]

private lemma jet_reg {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x v : Rˣ) :
    Jet (delta v) (reg M t (x*v) * reg M t (x/v))
      (reg M t x ^ 2) (reg M t x ^ 2 * seriesPart M t x) := by
  let E (u : R) := shiftedEuler t u M
  let a : R := ↑x⁻¹
  let b : R := ↑v⁻¹
  have hbase : Jet (delta v) (euler t M * euler t M) (euler t M ^ 2)
      (euler t M ^ 2 * 0) := ⟨0,by ring⟩
  have hx := jet_shifted ht a v M
  have hy := jet_shifted ht (x:R) v M
  have h := jet_prod (jet_prod hx hy) hbase
  rw [add_zero] at h
  rw [reg_eq ht, reg_eq ht, reg_eq ht]
  rw [show (x*v)⁻¹ = x⁻¹*v⁻¹ by simp [mul_comm],
      show (x/v)⁻¹ = x⁻¹*v by simp [div_eq_mul_inv,mul_comm], div_eq_mul_inv]
  simp only [Units.val_mul]
  have hprod : E (a*b) * E ((x:R)*(v:R)) * euler t M *
      (E (a*(v:R)) * E ((x:R)*b) * euler t M) =
      E (a*(v:R)) * E (a*b) * (E ((x:R)*(v:R)) * E ((x:R)*b)) *
        (euler t M * euler t M) := by ring
  unfold E a b at hprod
  rw [hprod]
  exact h

def sqTheta (M : ℕ) (t : R) (x : Rˣ) := th M t x ^ 2

/-- The numerator of X plus a constant independent of x, after clearing theta poles. -/
def tangentNumerator (M : ℕ) (t : R) (x : Rˣ) :=
  (x:R) * reg M t x ^ 2 + sqTheta M t x * seriesPart M t x

def folded (M : ℕ) (t : R) (x v : Rˣ) :=
  th M t (x*v) * th M t (x/v)

private lemma jet_folded {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x v : Rˣ) :
    Jet (delta v) (folded M t x v) (sqTheta M t x) (tangentNumerator M t x) := by
  have ha : Jet (delta v) ((1-(x:R)*(v:R)) * (1-(x:R)*(↑v⁻¹:R))) ((1-(x:R))^2) (x:R) :=
    ⟨0,by rw [linear_pair, mul_zero, add_zero]⟩
  have h := jet_mul ha (jet_reg ht x v)
  rw [folded, th_eq, th_eq, mul_mul_mul_comm, tangentNumerator, sqTheta,
      th_eq, mul_pow, div_eq_mul_inv, Units.val_mul, Units.val_mul]
  rw [add_comm, mul_assoc ((1-(x:R))^2)]
  exact h

lemma reg_one (M : ℕ) (t : R) : reg M t 1 = jacobi M t := by
  simp [reg, geomTheta, block_one, jacobi]

lemma polar_one (M : ℕ) (t : R) (x : Rˣ) : polar M t x 1 = sqTheta M t x := by
  simp [polar, sqTheta, pow_two]

lemma folded_secant {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x y v : Rˣ) :
    polar M t x y * folded M t 1 v =
      sqTheta M t x * folded M t y v - folded M t x v * sqTheta M t y := by
  have h := riemann ht x y 1 v
  rw [polar_one, polar_one] at h
  have hv (z : Rˣ) : polar M t z v = (v:R) * folded M t z v := by
    rw [polar, folded, mul_assoc]
  rw [hv, hv, hv] at h
  apply v.isUnit.mul_left_cancel
  rw [mul_sub (v:R), mul_left_comm (v:R) (polar M t x y), h]
  ring

def residue (M : ℕ) (t : R) (x y : Rˣ) :=
  polar M t x y * jacobi M t ^ 2 -
    (sqTheta M t x * tangentNumerator M t y - tangentNumerator M t x * sqTheta M t y)

lemma residue_zero_mod {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x y v : Rˣ) :
    ∃ e : R, delta v * residue M t x y = delta v ^ 2 * e := by
  obtain ⟨e₁,h₁⟩ := jet_folded ht 1 v
  obtain ⟨ex,hx⟩ := jet_folded ht x v
  obtain ⟨ey,hy⟩ := jet_folded ht y v
  have h₀ : sqTheta M t (1:Rˣ) = 0 := by simp [sqTheta, th_eq]
  have h₂ : tangentNumerator M t (1:Rˣ) = jacobi M t ^ 2 := by
    simp [tangentNumerator, h₀, reg_one]
  rw [h₀,h₂] at h₁
  have h := folded_secant ht x y v
  rw [h₁,hx,hy] at h
  refine ⟨polar M t x y * e₁ - sqTheta M t x * ey + ex * sqTheta M t y, ?_⟩
  unfold residue
  linear_combination -h

/-! ## Extract the quadratic coefficient at v = 1 -/

lemma residue_map {S : Type*} [CommRing S] (f : R →+* S) {M : ℕ} {t : R}
    (ht : t^(M+1) = 0) (x y : Rˣ) :
    f (residue M t x y) =
      residue M (f t) (Units.map f.toMonoidHom x) (Units.map f.toMonoidHom y) := by
  have ht' : (f t)^(M+1) = 0 := by rw [← map_pow, ht, map_zero]
  simp only [residue, polar, tangentNumerator, sqTheta, th_eq, reg_eq ht,
    reg_eq ht', seriesPart, ell, packet, shiftedEuler, euler,
    jacobi_product ht, jacobi_product ht']
  simp only [div_eq_mul_inv, mul_inv, ← map_inv, ← map_mul, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  simp only [map_add, map_sub, map_sum, map_prod, map_mul, map_pow, map_one, map_natCast]

theorem residue_zero {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x y : Rˣ) :
    residue M t x y = 0 := by
  let f : R →+* PowerSeries R := PowerSeries.C
  have ht' : (f t)^(M+1) = 0 := by rw [← map_pow, ht, map_zero]
  have hu : IsUnit (1 + (PowerSeries.X : PowerSeries R)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  obtain ⟨v,hv⟩ := hu
  have hd : delta v = PowerSeries.X^2 * (↑v⁻¹ : PowerSeries R) := by
    rw [delta_eq, hv, add_sub_cancel_left]
  obtain ⟨e,h⟩ := residue_zero_mod ht' (Units.map f.toMonoidHom x)
    (Units.map f.toMonoidHom y) v
  rw [← residue_map f ht, hd, mul_assoc, mul_pow] at h
  have h' : (↑v⁻¹:PowerSeries R) * f (residue M t x y) =
      PowerSeries.X ^ 2 * ((↑v⁻¹:PowerSeries R)^2 * e) := by
    apply PowerSeries.X_mul_cancel
    apply PowerSeries.X_mul_cancel
    linear_combination h
  have h'' := congrArg (PowerSeries.constantCoeff (R := R)) h'
  rw [map_mul, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul] at h''
  have hunit : IsUnit (PowerSeries.constantCoeff (↑v⁻¹:PowerSeries R)) :=
    IsUnit.map PowerSeries.constantCoeff ((v⁻¹).isUnit)
  have hres : PowerSeries.constantCoeff (f (residue M t x y)) = 0 := by
    apply hunit.mul_left_cancel
    rw [h'', mul_zero]
  exact (PowerSeries.constantCoeff_C _).symm.trans hres

/-! ## Tate X in the normalization of the paper -/

/-- The Tate X series without the term x/(1-x)^2.
The included k = 0 term is zero and the index a runs from 0 to M-1. -/
def tateTail (M : ℕ) (t : R) (x : Rˣ) :=
  ∑ a ∈ range M, ∑ k ∈ range (M+1),
    (k:R) * t^((a+1)*k) * ((x:R)^k + (↑x⁻¹:R)^k - 2)

theorem series_eq (M : ℕ) (t : R) (x : Rˣ) :
    seriesPart M t x = tateTail M t x + 2 * ell M t 1 M := by
  simp only [seriesPart, ell, packet, tateTail, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro a _
  refine sum_congr rfl ?_
  intro k _
  rw [pow_mul, mul_pow, mul_pow, mul_one]
  ring

/-- A denominator-free condition. For the intended x, 1-x is a unit. -/
def IsTateX (M : ℕ) (t : R) (x : Rˣ) (X : R) : Prop :=
  (1-(x:R))^2 * (X - tateTail M t x) = (x:R)

lemma tateX_of_inverse (M : ℕ) (t : R) (x : Rˣ) {c : R}
    (hc : (1-(x:R))*c = 1) :
    IsTateX M t x ((x:R)*c^2 + tateTail M t x) := by
  rw [IsTateX, add_sub_cancel_right, mul_left_comm, ← mul_pow, hc, one_pow, mul_one]

lemma numerator_eq {M : ℕ} {t X : R} {x : Rˣ} (hX : IsTateX M t x X) :
    tangentNumerator M t x = sqTheta M t x * (X + 2 * ell M t 1 M) := by
  rw [tangentNumerator, series_eq, sqTheta, th_eq]
  unfold IsTateX at hX
  linear_combination -(reg M t x ^ 2) * hX

/-- The polarized theta formula for the x-coordinate on the Tate curve.
There is no restriction on the characteristic or on x*y and x/y. -/
theorem tate_addition {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    {x y : Rˣ} {X Y : R} (hX : IsTateX M t x X) (hY : IsTateX M t y Y) :
    (jacobi M t)^2 * (y:R) * th M t (x*y) * th M t (x/y) =
      (Y-X) * th M t x ^ 2 * th M t y ^ 2 := by
  have h := residue_zero ht x y
  rw [residue, numerator_eq hX, numerator_eq hY, polar, sqTheta, sqTheta] at h
  linear_combination h

/-- The same identity with the unit product written out. -/
theorem tate_addition_product {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    {x y : Rˣ} {X Y : R} (hX : IsTateX M t x X) (hY : IsTateX M t y Y) :
    (∏ a ∈ range M, (1-t^(a+1))^3)^2 * (y:R) * th M t (x*y) * th M t (x/y) =
      (Y-X) * th M t x ^ 2 * th M t y ^ 2 := by
  rw [prod_pow, ← jacobi_product ht, tate_addition ht hX hY]

/-- A regular form of addition, with no affine-coordinate hypotheses. -/
theorem regular_addition {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x y : Rˣ) :
    (jacobi M t)^2 * (y:R) * th M t (x*y) * th M t (x/y) =
      reg M t x ^ 2 * reg M t y ^ 2 *
        (((y:R)-(x:R))*(1-(x:R)*(y:R)) +
          (1-(x:R))^2 * (1-(y:R))^2 * (tateTail M t y - tateTail M t x)) := by
  have h := residue_zero ht x y
  rw [residue, tangentNumerator, tangentNumerator, series_eq, series_eq,
      sqTheta, sqTheta, th_eq, th_eq, polar] at h
  linear_combination h

/-! ## First order specialization at the diagonal -/

/-- The finite derivative of the Tate tail in the multiplicative variable. -/
def dotTail (M : ℕ) (t : R) (x : Rˣ) :=
  ∑ a ∈ range M, ∑ k ∈ range (M+1),
    (k:R)^2 * t^((a+1)*k) * ((x:R)^k - (↑x⁻¹:R)^k)

/-- The difference quotient of `tateTail`, regular even at v = 1. -/
def diffTail (M : ℕ) (t : R) (x v : Rˣ) :=
  ∑ a ∈ range M, ∑ k ∈ range (M+1), (k:R) * t^((a+1)*k) *
    ((x:R)^k - (↑x⁻¹:R)^k * (↑v⁻¹:R)^k) * (∑ i ∈ range k, (v:R)^i)

lemma diffTail_one (M : ℕ) (t : R) (x : Rˣ) :
    diffTail M t x 1 = dotTail M t x := by
  simp only [diffTail, dotTail, inv_one, Units.val_one, one_pow, mul_one, sum_const,
    card_range, nsmul_eq_mul]
  refine sum_congr rfl ?_
  intro a _
  refine sum_congr rfl ?_
  intro k _
  ring

private lemma secant_term (x v : Rˣ) (k : ℕ) :
    (↑(x*v):R)^k + (↑(x*v)⁻¹:R)^k - ((x:R)^k + (↑x⁻¹:R)^k) =
    ((v:R)-1) * (((x:R)^k - (↑x⁻¹:R)^k * (↑v⁻¹:R)^k) *
        ∑ i ∈ range k, (v:R)^i) := by
  have h : ((v:R)-1) * (∑ i ∈ range k, (v:R)^i) = (v:R)^k-1 := by
    rw [mul_sum]
    trans ∑ i ∈ range k, ((v:R)^(i+1)-(v:R)^i)
    · refine sum_congr rfl ?_
      intro i _
      rw [pow_succ]
      ring
    · rw [sum_range_sub (fun i => (v:R)^i), pow_zero]
  have hv : (v:R)^k * (↑v⁻¹:R)^k = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
  rw [mul_left_comm ((v:R)-1), h, mul_inv, Units.val_mul, Units.val_mul, mul_pow, mul_pow]
  linear_combination (↑x⁻¹:R)^k * hv

lemma diffTail_eq (M : ℕ) (t : R) (x v : Rˣ) :
    tateTail M t (x*v) - tateTail M t x = ((v:R)-1) * diffTail M t x v := by
  rw [tateTail, tateTail, diffTail, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro a _
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl ?_
  intro k _
  rw [← mul_sub, sub_sub_sub_cancel_right, secant_term]
  ring

def leftDiag (M : ℕ) (t : R) (x v : Rˣ) :=
  (jacobi M t)^2 * (x:R) * th M t (x*(x*v)) * reg M t (v⁻¹)

def rightDiag (M : ℕ) (t : R) (x v : Rˣ) :=
  reg M t x ^ 2 * reg M t (x*v) ^ 2 *
    ((x:R)*(1-(x:R)*(↑(x*v):R)) +
      (1-(x:R))^2 * (1-(↑(x*v):R))^2 * diffTail M t x v)

lemma diag_step {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x v : Rˣ) :
    ((v:R)-1) * leftDiag M t x v = ((v:R)-1) * rightDiag M t x v := by
  have h := regular_addition ht x (x*v)
  rw [show x/(x*v) = v⁻¹ by simp [div_eq_mul_inv, mul_comm],
      th_eq M t (v⁻¹), diffTail_eq, Units.val_mul] at h
  have he : (x:R) * (v:R) * (1-(↑v⁻¹:R)) = (x:R) * ((v:R)-1) := by
    rw [mul_assoc, mul_sub, mul_one, Units.mul_inv]
  unfold leftDiag rightDiag
  rw [Units.val_mul]
  calc
    _ = (jacobi M t)^2 * ((x:R)*(v:R)*(1-(↑v⁻¹:R))) *
      th M t (x*(x*v)) * reg M t (v⁻¹) := by rw [he]; ring
    _ = _ := by linear_combination h

lemma diag_map {S : Type*} [CommRing S] (f : R →+* S) {M : ℕ} {t : R}
    (ht : t^(M+1) = 0) (x v : Rˣ) :
    f (leftDiag M t x v - rightDiag M t x v) =
      leftDiag M (f t) (Units.map f.toMonoidHom x) (Units.map f.toMonoidHom v) -
      rightDiag M (f t) (Units.map f.toMonoidHom x) (Units.map f.toMonoidHom v) := by
  have ht' : (f t)^(M+1) = 0 := by rw [← map_pow, ht, map_zero]
  simp only [leftDiag, rightDiag, th_eq, reg_eq ht, reg_eq ht', diffTail,
    shiftedEuler, euler, jacobi_product ht, jacobi_product ht']
  simp only [mul_inv, ← map_inv, ← map_mul, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  simp only [map_add, map_sub, map_sum, map_prod, map_mul, map_pow, map_one, map_natCast]

lemma diagonal_limit {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x : Rˣ) :
    leftDiag M t x 1 = rightDiag M t x 1 := by
  let c : R →+* PowerSeries R := PowerSeries.C
  let f : PowerSeries R →+* R := PowerSeries.constantCoeff
  let x' := Units.map c.toMonoidHom x
  have ht' : (c t)^(M+1) = 0 := by rw [← map_pow, ht, map_zero]
  have hu : IsUnit (1 + (PowerSeries.X : PowerSeries R)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  obtain ⟨v,hv⟩ := hu
  have h := diag_step ht' x' v
  rw [hv, add_sub_cancel_left] at h
  have h₁ : Units.map f.toMonoidHom x' = x := by
    apply Units.ext
    exact PowerSeries.constantCoeff_C _
  have h₂ : Units.map f.toMonoidHom v = 1 := by
    apply Units.ext
    change PowerSeries.constantCoeff (v : PowerSeries R) = 1
    simp [hv]
  have h₃ := diag_map f ht' x' v
  rw [PowerSeries.X_mul_cancel h, sub_self, map_zero, h₁, h₂,
      show f (c t) = t from PowerSeries.constantCoeff_C _] at h₃
  exact sub_eq_zero.mp h₃.symm

theorem regular_diagonal {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x : Rˣ) :
    (jacobi M t)^3 * (x:R) * th M t (x^2) =
      reg M t x ^ 4 * ((x:R)*(1-(x:R)^2) + (1-(x:R))^4 * dotTail M t x) := by
  have h := diagonal_limit ht x
  simp only [leftDiag, rightDiag, mul_one, inv_one, reg_one, diffTail_one] at h
  rw [pow_two x]
  linear_combination h

/-- `x ∂X/∂x` on the Tate model, with c the inverse of (1-x). -/
def tateDotX (M : ℕ) (t : R) (x : Rˣ) (c : R) :=
  (x:R) * (1+(x:R)) * c^3 + dotTail M t x

/-- The normalization of the second net value, with the sign for 2Y+X. -/
theorem tate_diagonal {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (x : Rˣ) {c : R} (hc : (1-(x:R))*c = 1) :
    (jacobi M t)^3 * (x:R) * th M t (x^2) =
      th M t x ^ 4 * tateDotX M t x c := by
  rw [regular_diagonal ht, tateDotX, th_eq, mul_pow]
  have h3 : (1-(x:R))^3 * c^3 = 1 := by rw [← mul_pow, hc, one_pow]
  linear_combination - (reg M t x ^ 4 * (x:R) * (1-(x:R)^2)) * h3

/-- A regular divided difference for the X-coordinate. The parameters c and d
are the inverses of 1-x and 1-xv. -/
def slope (M : ℕ) (t : R) (x v : Rˣ) (c d : R) :=
  (x:R) * (1-(x:R)^2*(v:R)) * c^2 * d^2 + diffTail M t x v

def tateX (M : ℕ) (t : R) (x : Rˣ) (c : R) :=
  (x:R)*c^2 + tateTail M t x

theorem slope_identity (M : ℕ) (t : R) (x v : Rˣ)
    {c d : R} (hc : (1-(x:R))*c = 1) (hd : (1-(↑(x*v):R))*d = 1) :
    tateX M t (x*v) d - tateX M t x c = ((v:R)-1) * slope M t x v c d := by
  have hc2 : (1-(x:R))^2*c^2 = 1 := by rw [← mul_pow, hc, one_pow]
  have hd2 : (1-(x:R)*(v:R))^2*d^2 = 1 := by
    rw [Units.val_mul] at hd
    rw [← mul_pow, hd, one_pow]
  rw [tateX, tateX, slope, Units.val_mul]
  linear_combination diffTail_eq M t x v - ((x:R)*(v:R)*d^2) * hc2 + ((x:R)*c^2) * hd2

theorem slope_one (M : ℕ) (t : R) (x : Rˣ) {c : R} (hc : (1-(x:R))*c = 1) :
    slope M t x 1 c c = tateDotX M t x c := by
  rw [slope, Units.val_one, diffTail_one, tateDotX]
  linear_combination ((x:R)*(1+(x:R))*c^3) * hc

/-! ## Arbitrary-rank theta nets

The value is exactly the theta expression of `Scales`. The single and pair
arguments occur in the weight only through units, so the numerator may
vanish anywhere. No cancellation of a theta value is used.
-/

lemma th_inv {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x : Rˣ) :
    th M t x⁻¹ = -(↑x⁻¹:R) * th M t x := by
  rw [th_eq, th_eq, reg_eq ht, reg_eq ht, inv_inv]
  have h : 1-(↑x⁻¹:R) = -(↑x⁻¹:R)*(1-(x:R)) := by
    rw [neg_mul, mul_sub, mul_one, Units.inv_mul]
    ring
  rw [h]
  ring

lemma polar_anti {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x y : Rˣ) :
    polar M t y x = -polar M t x y := by
  rw [polarization ht, polarization ht]
  ring

lemma polar_cycle {M : ℕ} {t : R} (ht : t^(M+1) = 0) (x y z : Rˣ) :
    polar M t x y * th M t z ^ 2 + polar M t y z * th M t x ^ 2 +
    polar M t z x * th M t y ^ 2 = 0 := by
  have h := riemann ht x y z 1
  rw [polar_one, polar_one, polar_one, sqTheta, sqTheta, sqTheta, polar_anti ht z x] at h
  linear_combination h

section Nets

open ECIdentity.Scales
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- g stands for γΛ. -/
def net (M : ℕ) (t : R) (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ)
    (v : ι → ℤ) := value v g U x y (th M t)

lemma net_product (M : ℕ) (t : R) (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ)
    (u v : ι → ℤ) :
    net M t g U x y (u+v) * net M t g U x y (u-v) =
    (thetaScale u g U x y).val ^ 2 * (thetaScale v g U x y).val ^ 2 *
      (g:R)^2 * polar M t (argument u U) (argument v U) := by
  unfold net value
  rw [mul_mul_mul_comm, ← Units.val_mul, scale_pair, ← quotient_mul (-1),
      quotient_neg, argument_add, argument_sub, argument_dilate, zpow_neg_one,
      polar, div_eq_mul_inv]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  ring

/-- A rescaled alternating product gives the Ward identity, even at every zero. -/
theorem net_ward {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ) (u v w : ι → ℤ) :
    let W := net M t g U x y
    W (u+v) * W (u-v) * W w ^ 2 + W (v+w) * W (v-w) * W u ^ 2 +
      W (w+u) * W (w-u) * W v ^ 2 = 0 := by
  dsimp only
  rw [net_product, net_product, net_product]
  unfold net value
  linear_combination ((thetaScale u g U x y).val ^ 2 * (thetaScale v g U x y).val ^ 2 *
    (thetaScale w g U x y).val ^ 2 * (g:R)^2) *
      polar_cycle ht (argument u U) (argument v U) (argument w U)

theorem net_polar {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ) (u v : ι → ℤ)
    {γ X Y : R} (hg : (g:R) = γ * jacobi M t) (hX : IsTateX M t (argument u U) X)
    (hY : IsTateX M t (argument v U) Y) :
    let W := net M t g U x y
    W (u+v) * W (u-v) = γ^2 * (Y-X) * W u ^ 2 * W v ^ 2 := by
  dsimp only
  rw [net_product, hg, polar]
  unfold net value
  linear_combination ((thetaScale u g U x y).val ^ 2 * (thetaScale v g U x y).val ^ 2 *
    γ^2) * tate_addition ht hX hY

theorem net_double {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ) (u : ι → ℤ)
    {γ c : R} (hg : (g:R) = γ * jacobi M t)
    (hc : (1-(argument u U).val)*c = 1) :
    let W := net M t g U x y
    W (u+u) = γ^3 * tateDotX M t (argument u U) c * W u ^ 4 := by
  dsimp only
  rw [show u+u = dilate 2 u by funext i; simp [dilate, two_mul]]
  unfold net value
  rw [← quotient_mul, quotient_power, argument_dilate, show chooseTwo 2 = 1 by decide,
      show (2:ℤ)^2-1 = 3 by decide, zpow_ofNat, zpow_one, zpow_ofNat]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, hg]
  linear_combination ((thetaScale u g U x y).val ^ 4 * γ^3) *
    tate_diagonal ht (argument u U) hc

/-- No theta unit is required except the fixed normalization factors in the scale. -/
theorem netLaw_of_one {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ) (e : ι → ℤ)
    (he : net M t g U x y e = 1) :
    ECIdentity.Telescope.NetLaw (net M t g U x y) e where
  zero := by
    simp [net, value, argument, th_eq]
  odd := by
    intro v
    rw [show -v = dilate (-1) v by funext i; simp [dilate]]
    exact theta_odd v g U x y (th M t) (th_inv ht)
  one := he
  ward := net_ward ht g U x y


/-- The elementary unit vectors of the integral index group. -/
def basisIdx (i j : ι) : ℤ := if i = j then 1 else 0

lemma basis_argument (U : ι → Rˣ) (i : ι) : argument (basisIdx i) U = U i := by
  simp [argument, basisIdx]

lemma basis_scale (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ) (i : ι) :
    thetaScale (basisIdx i) g U x y = (x i)⁻¹ := by
  have ha (k : ι) : Scales.A (basisIdx i) k = basisIdx i k := by
    by_cases h : i = k <;> simp [Scales.A, basisIdx, h]
  have hb (k l : ι) : Scales.B (basisIdx i) k l = 0 := by
    by_cases h : i = k
    · subst k
      by_cases hi : i = l <;> simp [Scales.B, basisIdx, hi]
    · simp [Scales.B, basisIdx, h]
  have hc (k : ι) : chooseTwo (basisIdx i k) = 0 := by
    by_cases h : i = k <;> simp [chooseTwo, basisIdx, h]
  simp only [thetaScale, Scales.D, mixed, ha, hb, hc]
  simp [basisIdx]

lemma basis_one (M : ℕ) (t : R) (g : Rˣ)
    (U x : ι → Rˣ) (y : ι → ι → Rˣ) (i : ι)
    (hi : (x i:R) = th M t (U i)) :
    net M t g U x y (basisIdx i) = 1 := by
  rw [net, value, basis_scale, basis_argument, ← hi, Units.inv_mul]

theorem netLaw {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ) (i : ι)
    (hi : (x i:R) = th M t (U i)) :
    ECIdentity.Telescope.NetLaw (net M t g U x y) (basisIdx i) :=
  netLaw_of_one ht g U x y (basisIdx i) (basis_one M t g U x y i hi)

theorem basis_double {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ) (i : ι)
    {γ c : R} (hg : (g:R) = γ * jacobi M t)
    (hi : (x i:R) = th M t (U i)) (hc : (1-(U i:R))*c = 1) :
    net M t g U x y (basisIdx i + basisIdx i) = γ^3 * tateDotX M t (U i) c := by
  have h := net_double ht g U x y (basisIdx i) hg (c := c)
    (by rw [basis_argument]; exact hc)
  dsimp only at h
  rw [basis_argument, basis_one M t g U x y i hi, one_pow, mul_one] at h
  exact h


lemma basis_pair_scale (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ) {i j : ι} (hij : i < j) :
    thetaScale (basisIdx i + basisIdx j) g U x y = (y i j)⁻¹ := by
  let v := basisIdx i + basisIdx j
  have hsum : ∑ k, v k = 2 := by
    simp [v, sum_add_distrib, basisIdx]
  have he (k : ι) : v k = 0 ∨ v k = 1 := by
    by_cases hi : i = k
    · subst k
      simp [v, basisIdx, hij.ne']
    · by_cases hj : j = k <;> simp [v, basisIdx, hi, hj]
  have ha (k : ι) : Scales.A v k = 0 := by
    rw [Scales.A, hsum]
    rcases he k with h|h <;> rw [h] <;> ring
  have hb (k l : ι) : Scales.B v k l = if i = k then if j = l then 1 else 0 else 0 := by
    by_cases hi : i = k
    · subst k
      by_cases hj : j = l
      · subst l
        simp [v, Scales.B, basisIdx, hij, hij.ne, hij.ne']
      · by_cases hl : i = l
        · subst l
          simp [Scales.B, hij.ne']
        · simp [Scales.B, v, basisIdx, hj, hl]
    · by_cases hj : j = k
      · subst k
        by_cases hl : i = l
        · subst l
          simp [Scales.B, hij.ne, not_lt_of_ge hij.le]
        by_cases hh : j = l
        · subst l
          simp [Scales.B, hij.ne]
        simp [Scales.B, v, basisIdx, hl, hh, hij.ne]
      · simp [Scales.B, v, basisIdx, hi, hj]
  have hc (k : ι) : chooseTwo (v k) = 0 := by
    rcases he k with h|h <;> simp [h, chooseTwo]
  have d : Scales.D v = 1 := by
    have hr (k : ι) : (∑ l, Scales.B v k l) = if i=k then 1 else 0 := by
      by_cases hh : i=k <;> simp [hb, hh]
    simp [Scales.D, ha, hr]
  have hm : mixed v x y = y i j := by
    have hr (k : ι) : (∏ l, y k l ^ Scales.B v k l) = if i=k then y k j else 1 := by
      by_cases hh : i=k <;> simp [hb, hh]
    simp [mixed, ha, hr]
  change thetaScale v _ _ _ _ = _
  simp [thetaScale, hc, d, hm]

theorem basis_pair_one (M : ℕ) (t : R) (g : Rˣ)
    (U x : ι → Rˣ) (y : ι → ι → Rˣ) {i j : ι} (hij : i < j)
    (hy : (y i j:R) = th M t (U i * U j)) :
    net M t g U x y (basisIdx i + basisIdx j) = 1 := by
  rw [net, value, basis_pair_scale g U x y hij, argument_add, basis_argument, basis_argument,
      ← hy, Units.inv_mul]


/-! ## Full four-index elliptic net relation -/

omit [LinearOrder ι] in
private lemma single_shift (p q s : ι → ℤ) (i : ι) :
    Scales.A (p+q+s) i + Scales.A (p-q) i + Scales.A s i =
      Scales.A (p+s) i + Scales.A p i + (Scales.A (q+s) i + Scales.A q i) := by
  simp only [Scales.A, Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_sub_distrib]
  ring

omit [Fintype ι] in
private lemma pair_shift (p q s : ι → ℤ) (i j : ι) :
    Scales.B (p+q+s) i j + Scales.B (p-q) i j + Scales.B s i j =
      Scales.B (p+s) i j + Scales.B p i j + (Scales.B (q+s) i j + Scales.B q i j) := by
  by_cases h : i < j <;> simp [Scales.B, h]
  ring

private lemma mix_shift (p q s : ι → ℤ) (x : ι → Rˣ) (y : ι → ι → Rˣ) :
    mixed (p+q+s) x y * mixed (p-q) x y * mixed s x y =
      (mixed (p+s) x y * mixed p x y) * (mixed (q+s) x y * mixed q x y) := by
  let F (a : ι → ℤ) := ∏ i, x i ^ Scales.A a i
  let G (a : ι → ℤ) := ∏ i, ∏ j, y i j ^ Scales.B a i j
  have hf : F (p+q+s) * F (p-q) * F s = (F (p+s)*F p)*(F (q+s)*F q) := by
    simp only [F, ← prod_mul_distrib, ← zpow_add, single_shift]
  have hg : G (p+q+s) * G (p-q) * G s = (G (p+s)*G p)*(G (q+s)*G q) := by
    simp only [G, ← prod_mul_distrib, ← zpow_add, pair_shift]
  calc
    _ = (F (p+q+s) * F (p-q) * F s) * (G (p+q+s) * G (p-q) * G s) := by
      simp only [mixed, F, G]
      ac_rfl
    _ = _ := by
      rw [hf, hg]
      simp only [mixed, F, G]
      ac_rfl

private lemma binom_shift (p q s : ℤ) :
    chooseTwo (p+q+s) + chooseTwo (p-q) + chooseTwo s =
      q + (chooseTwo (p+s) + chooseTwo p + (chooseTwo (q+s) + chooseTwo q)) := by
  have h : 2*(chooseTwo (p+q+s) + chooseTwo (p-q) + chooseTwo s) =
      2*(q + (chooseTwo (p+s) + chooseTwo p + (chooseTwo (q+s) + chooseTwo q))) := by
    simp only [mul_add, twice_chooseTwo]
    ring
  omega

theorem weight_shift (p q s : ι → ℤ) (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ) :
    thetaScale (p+q+s) g U x y * thetaScale (p-q) g U x y * thetaScale s g U x y =
    g * argument q U * (thetaScale (p+s) g U x y * thetaScale p g U x y) *
      (thetaScale (q+s) g U x y * thetaScale q g U x y) := by
  let a (v : ι → ℤ) := g ^ (Scales.D v - 1)
  let b (v : ι → ℤ) := ∏ i, U i ^ chooseTwo (v i)
  let c (v : ι → ℤ) := (mixed v x y)⁻¹
  have ha : a (p+q+s) * a (p-q) * a s = g * ((a (p+s)*a p)*(a (q+s)*a q)) := by
    have h := mix_shift p q s (fun _ => g) (fun _ _ => g)
    simp only [mixed_const] at h
    simp only [a, zpow_sub, zpow_one]
    calc
      _ = (g ^ Scales.D (p+q+s) * g ^ Scales.D (p-q) * g ^ Scales.D s) *
          (g⁻¹ * g⁻¹ * g⁻¹) := by ac_rfl
      _ = _ := by
        rw [h]
        conv_lhs => rw [← one_mul (_ * _), ← mul_inv_cancel g]
        ac_rfl
  have hb : b (p+q+s) * b (p-q) * b s =
      argument q U * ((b (p+s)*b p)*(b (q+s)*b q)) := by
    simp only [b, argument, ← prod_mul_distrib, ← zpow_add, Pi.add_apply,
      Pi.sub_apply, binom_shift]
  have hc : c (p+q+s) * c (p-q) * c s = (c (p+s)*c p)*(c (q+s)*c q) := by
    simp only [c, ← mul_inv, mix_shift]
  have hscale (v : ι → ℤ) : thetaScale v g U x y = a v * b v * c v := rfl
  simp only [hscale]
  calc
    _ = (a (p+q+s) * a (p-q) * a s) * (b (p+q+s) * b (p-q) * b s) *
        (c (p+q+s) * c (p-q) * c s) := by ac_rfl
    _ = _ := by rw [ha, hb, hc]; ac_rfl

private lemma shifted_term (M : ℕ) (t : R) (g : Rˣ)
    (U x : ι → Rˣ) (y : ι → ι → Rˣ) (p q r s : ι → ℤ) :
    let W := net M t g U x y
    let L (u : ι → ℤ) := (thetaScale u g U x y).val
    let A (u : ι → ℤ) := argument u U
    (W (p+q+s)*W (p-q)*W (r+s)*W r) * L s =
      ((g:R) * (L (p+s)*L p) * (L (q+s)*L q) * (L (r+s)*L r)) *
        (shiftPolar M t (A s) (A p) (A q) * th M t (A r*A s) * th M t (A r)) := by
  dsimp only
  have h := congrArg Units.val (weight_shift p q s g U x y)
  simp only [Units.val_mul] at h
  unfold net value shiftPolar
  rw [argument_add, argument_add, argument_sub, argument_dilate, zpow_neg_one,
      argument_add, div_eq_mul_inv]
  calc
    _ = ((thetaScale (p+q+s) g U x y).val * (thetaScale (p-q) g U x y).val *
        (thetaScale s g U x y).val) *
        ((thetaScale (r+s) g U x y).val * (thetaScale r g U x y).val) *
        (th M t (argument p U * argument q U * argument s U) *
        th M t (argument p U * (argument q U)⁻¹) *
        th M t (argument r U * argument s U) * th M t (argument r U)) := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

/-- The complete four-index relation. This is stronger than the specialization
at s = 0. The identity does not require division by any net value. -/
theorem net_shifted_ward {M : ℕ} {t : R} (ht : t^(M+1) = 0)
    (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ) (p q r s : ι → ℤ) :
    let W := net M t g U x y
    W (p+q+s)*W (p-q)*W (r+s)*W r + W (q+r+s)*W (q-r)*W (p+s)*W p +
      W (r+p+s)*W (r-p)*W (q+s)*W q = 0 := by
  dsimp only
  apply (thetaScale s g U x y).isUnit.mul_right_cancel
  rw [add_mul, add_mul, shifted_term, shifted_term, shifted_term, zero_mul]
  let L (u : ι → ℤ) := (thetaScale u g U x y).val
  linear_combination ((g:R) * (L (p+s)*L p) * (L (q+s)*L q) * (L (r+s)*L r)) *
    shifted_cycle ht (argument s U) (argument p U) (argument q U) (argument r U)

end Nets

/-! ## Passing from all finite cuts to one explicit series

The n-th coefficient takes the n-th finite window. Coherence is proved
for each family by bounding the powers of t outside the smaller window.
-/

noncomputable section Formal

open ECIdentity.Uniqueness

def assemble (a : ℕ → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun n => PowerSeries.coeff n (a n))

lemma cut_eq_iff (k : ℕ) (f g : PowerSeries R) :
    cut R k f = cut R k g ↔
      ∀ i, i < k+1 → PowerSeries.coeff i f = PowerSeries.coeff i g := by
  rw [← sub_eq_zero, ← map_sub, cut, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

lemma cut_assemble (a : ℕ → PowerSeries R)
    (h : ∀ k m, k ≤ m → cut R k (a m) = cut R k (a k)) (n : ℕ) :
    cut R n (assemble a) = cut R n (a n) := by
  rw [cut_eq_iff]
  intro i hi
  rw [assemble, PowerSeries.coeff_mk]
  exact ((cut_eq_iff i _ _).mp (h i n (by omega)) i (Nat.lt_succ_self i)).symm

lemma ext_cuts {f g : PowerSeries R} (h : ∀ n, cut R n f = cut R n g) : f = g := by
  apply sub_eq_zero.mp
  apply zero_of_cuts
  intro n
  rw [map_sub, h, sub_self]

def thetaSeries (t : PowerSeries R) (z : (PowerSeries R)ˣ) : PowerSeries R :=
  assemble (fun n => th n t z)

def lambdaSeries (t : PowerSeries R) : PowerSeries R :=
  assemble (fun n => jacobi n t)

def tailSeries (t : PowerSeries R) (z : (PowerSeries R)ˣ) : PowerSeries R :=
  assemble (fun n => tateTail n t z)

def dotSeries (t : PowerSeries R) (z : (PowerSeries R)ˣ) (c : PowerSeries R) :
    PowerSeries R := assemble (fun n => tateDotX n t z c)

abbrev unitMap {S : Type*} [CommRing S] (f : R →+* S) : Rˣ →* Sˣ := Units.map f.toMonoidHom

lemma zp_map {S : Type*} [CommRing S] (f : R →+* S) (x : Rˣ) (n : ℤ) :
    f (zp x n) = zp (unitMap f x) n := by
  rw [zp, zp, ← map_zpow]
  rfl

lemma th_map {S : Type*} [CommRing S] (f : R →+* S) (M : ℕ) (t : R) (x : Rˣ) :
    f (th M t x) = th M (f t) (unitMap f x) := by
  simp only [th, theta, map_sum, map_mul, zp_map, B, A, apply_ite f, map_neg, map_pow,
    map_one]

lemma th_stable {M N : ℕ} {t : R} (ht : t^(M+1) = 0) (h : M ≤ N) (x : Rˣ) :
    th N t x = th M t x := by
  symm
  unfold th theta
  apply sum_subset
  · intro i hi
    simp only [spanIdx, mem_Icc] at hi ⊢
    omega
  · intro i _ hi
    simp only [spanIdx, mem_Icc] at hi
    rw [B_outside ht i (by omega), zero_mul]

theorem cut_theta {t : PowerSeries R} (ht : t.constantCoeff = 0)
    (z : (PowerSeries R)ˣ) (n : ℕ) :
    cut R n (thetaSeries t z) = th n (cut R n t) (unitMap (cut R n) z) := by
  rw [thetaSeries, cut_assemble, th_map]
  intro k m h
  rw [th_map, th_map, th_stable (cut_nilpotent t ht k) h]

lemma jacobi_map {S : Type*} [CommRing S] (f : R →+* S) (M : ℕ) (t : R) :
    f (jacobi M t) = jacobi M (f t) := by
  simp only [jacobi, A, map_sum, map_mul, map_pow, map_add, map_neg, map_natCast,
    map_one, map_ofNat]

theorem cut_lambda {t : PowerSeries R} (ht : t.constantCoeff = 0) (n : ℕ) :
    cut R n (lambdaSeries t) = jacobi n (cut R n t) := by
  rw [lambdaSeries, cut_assemble, jacobi_map]
  intro k m h
  rw [jacobi_map, jacobi_map]
  symm
  unfold jacobi
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  rw [mem_range] at hi
  rw [A_vanish (cut_nilpotent t ht k) (by omega : k < i), zero_mul]

lemma window_stable {M N : ℕ} {t : R} (ht : t^(M+1) = 0) (h : M ≤ N)
    (F : ℕ → ℕ → R) (hz : ∀ a, F a 0 = 0) :
    ∑ a ∈ range N, ∑ k ∈ range (N+1), F a k * t^((a+1)*k) =
      ∑ a ∈ range M, ∑ k ∈ range (M+1), F a k * t^((a+1)*k) := by
  simp_rw [← sum_product']
  symm
  apply sum_subset
  · intro p hp
    simp only [mem_product, mem_range] at hp ⊢
    omega
  · rintro ⟨a,k⟩ _ hp
    simp only [mem_product, mem_range] at hp
    by_cases hk : k = 0
    · rw [hk, hz, zero_mul]
    have h₁ := Nat.mul_le_mul_right k (by omega : 1 ≤ a+1)
    have h₂ := Nat.mul_le_mul_left (a+1) (by omega : 1 ≤ k)
    have h₃ : M+1 ≤ (a+1)*k := by omega
    rw [pow_eq_zero_of_le h₃ ht, mul_zero]

lemma unitMap_val {S : Type*} [CommRing S] (f : R →+* S) (x : Rˣ) :
    ↑(unitMap f x) = f ↑x := rfl

lemma tateTail_map {S : Type*} [CommRing S] (f : R →+* S) (M : ℕ) (t : R) (x : Rˣ) :
    f (tateTail M t x) = tateTail M (f t) (unitMap f x) := by
  simp only [tateTail, map_sum, map_mul, map_add, map_sub, map_natCast, map_pow, map_ofNat,
    ← map_inv, unitMap_val]

lemma dot_map {S : Type*} [CommRing S] (f : R →+* S) (M : ℕ) (t : R) (x : Rˣ) (c : R) :
    f (tateDotX M t x c) = tateDotX M (f t) (unitMap f x) (f c) := by
  simp only [tateDotX, dotTail, map_sum, map_mul, map_add, map_sub, map_natCast,
    map_pow, map_one, ← map_inv, unitMap_val]

theorem cut_tail {t : PowerSeries R} (ht : t.constantCoeff = 0)
    (z : (PowerSeries R)ˣ) (n : ℕ) :
    cut R n (tailSeries t z) = tateTail n (cut R n t) (unitMap (cut R n) z) := by
  rw [tailSeries, cut_assemble, tateTail_map]
  intro k m h
  rw [tateTail_map, tateTail_map]
  let x := unitMap (cut R k) z
  let F := fun (_ j : ℕ) => j * (x.val^j + (x⁻¹).val^j - 2)
  have he := window_stable (cut_nilpotent t ht k) h F (by intro; simp [F])
  simpa only [F, x, mul_right_comm _ ((cut R k t)^_), tateTail] using he

theorem cut_dot {t : PowerSeries R} (ht : t.constantCoeff = 0)
    (z : (PowerSeries R)ˣ) (c : PowerSeries R) (n : ℕ) :
    cut R n (dotSeries t z c) = tateDotX n (cut R n t) (unitMap (cut R n) z) (cut R n c) := by
  rw [dotSeries, cut_assemble, dot_map]
  intro k m h
  rw [dot_map, dot_map, tateDotX, tateDotX]
  congr 1
  let x := unitMap (cut R k) z
  let F := fun (_ j : ℕ) => (j:_)^2 * (x.val^j - (x⁻¹).val^j)
  have he := window_stable (cut_nilpotent t ht k) h F (by intro; simp [F])
  simpa only [F, x, mul_right_comm _ ((cut R k t)^_), dotTail] using he

/-- The standard Tate coordinate condition in the power series ring. -/
def IsSeriesX (t : PowerSeries R) (z : (PowerSeries R)ˣ) (X : PowerSeries R) :=
  (1-z.val)^2 * (X-tailSeries t z) = z.val

lemma cut_X {t : PowerSeries R} (ht : t.constantCoeff = 0)
    {z : (PowerSeries R)ˣ} {X : PowerSeries R} (hx : IsSeriesX t z X) (n : ℕ) :
    IsTateX n (cut R n t) (unitMap (cut R n) z) (cut R n X) := by
  unfold IsSeriesX at hx
  have h := congrArg (cut R n) hx
  rw [map_mul, map_pow, map_sub, map_one, map_sub, cut_tail ht] at h
  exact h

lemma theta_constant {t : PowerSeries R} (ht : t.constantCoeff = 0)
    (z : (PowerSeries R)ˣ) :
    (thetaSeries t z).constantCoeff = 1 - z.val.constantCoeff := by
  have h := (cut_eq_iff 0 _ _).mp (show cut R 0 (thetaSeries t z) = cut R 0 (th 0 t z) by
    rw [cut_theta ht, th_map]) 0 (by omega)
  rw [PowerSeries.coeff_zero_eq_constantCoeff, th_eq] at h
  have h₁ : reg 0 t z = 1 := by simp [reg, geomTheta, block, zp, A_zero]
  rw [h, h₁, mul_one, map_sub, map_one]

lemma lambda_constant {t : PowerSeries R} (ht : t.constantCoeff = 0) :
    (lambdaSeries t).constantCoeff = 1 := by
  have h := (cut_eq_iff 0 _ _).mp (show cut R 0 (lambdaSeries t) = cut R 0 (jacobi 0 t) by
    rw [cut_lambda ht, jacobi_map]) 0 (by omega)
  rw [PowerSeries.coeff_zero_eq_constantCoeff] at h
  simp [h, jacobi, A_zero]

section SeriesNets
open ECIdentity.Scales

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

def seriesNet (t : PowerSeries R) (g : (PowerSeries R)ˣ)
    (U x : ι → (PowerSeries R)ˣ) (y : ι → ι → (PowerSeries R)ˣ) (v : ι → ℤ) :=
  value v g U x y (thetaSeries t)

omit [LinearOrder ι] in
lemma argument_map {S : Type*} [CommRing S] (f : R →+* S)
    (v : ι → ℤ) (U : ι → Rˣ) :
    unitMap f (argument v U) = argument v (unitMap f ∘ U) := by
  simp only [argument, Function.comp_apply, map_prod, map_zpow]

lemma scale_map {S : Type*} [CommRing S] (f : R →+* S)
    (v : ι → ℤ) (g : Rˣ) (U x : ι → Rˣ) (y : ι → ι → Rˣ) :
    unitMap f (thetaScale v g U x y) =
      thetaScale v (unitMap f g) (unitMap f ∘ U) (unitMap f ∘ x) (fun i => unitMap f ∘ y i) := by
  simp only [thetaScale, mixed, Function.comp_apply, map_prod, map_mul, map_zpow, map_inv]

theorem cut_net {t : PowerSeries R} (ht : t.constantCoeff = 0) (g : (PowerSeries R)ˣ)
    (U x : ι → (PowerSeries R)ˣ) (y : ι → ι → (PowerSeries R)ˣ) (n : ℕ) :
    cut R n ∘ seriesNet t g U x y =
      net n (cut R n t) (unitMap (cut R n) g) (unitMap (cut R n) ∘ U)
        (unitMap (cut R n) ∘ x) (fun i => unitMap (cut R n) ∘ y i) := by
  funext v
  rw [Function.comp_apply, seriesNet, value, map_mul, ← unitMap_val, scale_map, cut_theta ht,
      argument_map, net, value]

theorem series_full {t : PowerSeries R} (ht : t.constantCoeff = 0) (g : (PowerSeries R)ˣ)
    (U x : ι → (PowerSeries R)ˣ) (y : ι → ι → (PowerSeries R)ˣ) :
    FullIdentity (seriesNet t g U x y) := by
  apply FullIdentity.of_cuts
  intro n
  rw [cut_net ht]
  exact net_shifted_ward (cut_nilpotent t ht n) _ _ _ _

theorem series_polar {t : PowerSeries R} (ht : t.constantCoeff = 0)
    (g : (PowerSeries R)ˣ) (U x : ι → (PowerSeries R)ˣ)
    (y : ι → ι → (PowerSeries R)ˣ) (u v : ι → ℤ) {γ X Y : PowerSeries R}
    (hg : g.val = γ * lambdaSeries t) (hX : IsSeriesX t (argument u U) X)
    (hY : IsSeriesX t (argument v U) Y) :
    let W := seriesNet t g U x y
    W (u+v) * W (u-v) = γ^2 * (Y-X) * W u ^ 2 * W v ^ 2 := by
  apply ext_cuts
  intro n
  let f := cut R n
  have hh : (unitMap f g).val = f γ * jacobi n (f t) := by
    rw [unitMap_val, hg, map_mul, cut_lambda ht]
  have hu := cut_X ht hX n
  have hv := cut_X ht hY n
  rw [argument_map] at hu hv
  have h := net_polar (cut_nilpotent t ht n) (unitMap f g) (unitMap f ∘ U) (unitMap f ∘ x)
    (fun i => unitMap f ∘ y i) u v hh hu hv
  dsimp only at h ⊢
  dsimp only [f] at h
  rw [← cut_net ht] at h
  simpa only [Function.comp_apply, map_sub, map_mul, map_pow] using h

lemma theta_inv {t : PowerSeries R} (ht : t.constantCoeff = 0) (z : (PowerSeries R)ˣ) :
    thetaSeries t z⁻¹ = -(↑z⁻¹ : PowerSeries R) * thetaSeries t z := by
  apply ext_cuts
  intro n
  rw [cut_theta ht, map_inv, map_mul, map_neg, cut_theta ht, th_inv (cut_nilpotent t ht n),
      ← map_inv, unitMap_val]

theorem series_odd {t : PowerSeries R} (ht : t.constantCoeff = 0)
    (g : (PowerSeries R)ˣ) (U x : ι → (PowerSeries R)ˣ) (y : ι → ι → (PowerSeries R)ˣ)
    (v : ι → ℤ) :
    seriesNet t g U x y (-v) = -seriesNet t g U x y v := by
  rw [show -v = dilate (-1) v by funext i; simp [dilate]]
  exact theta_odd v g U x y (thetaSeries t) (theta_inv ht)

theorem series_zero {t : PowerSeries R} (ht : t.constantCoeff = 0)
    (g : (PowerSeries R)ˣ) (U x : ι → (PowerSeries R)ˣ) (y : ι → ι → (PowerSeries R)ˣ) :
    seriesNet t g U x y 0 = 0 := by
  have h₀ : thetaSeries t 1 = 0 := by
    apply zero_of_cuts
    intro n
    rw [cut_theta ht, map_one, th_eq, Units.val_one, sub_self, zero_mul]
  simp [seriesNet, value, argument, h₀]

omit [Fintype ι] in
lemma axis_eq (i : ι) : axis i = basisIdx i := by
  funext j
  by_cases h : i = j
  · subst j
    simp [axis, basisIdx]
  simp [axis, basisIdx, h, Ne.symm h]

theorem series_single {t : PowerSeries R} (g : (PowerSeries R)ˣ)
    (U x : ι → (PowerSeries R)ˣ) (y : ι → ι → (PowerSeries R)ˣ) (i : ι)
    (hi : (x i).val = thetaSeries t (U i)) :
    seriesNet t g U x y (axis i) = 1 := by
  rw [axis_eq, seriesNet, value, basis_scale, basis_argument, ← hi, Units.inv_mul]

theorem series_pair {t : PowerSeries R} (g : (PowerSeries R)ˣ)
    (U x : ι → (PowerSeries R)ˣ) (y : ι → ι → (PowerSeries R)ˣ) {i j : ι} (hij : i < j)
    (hy : (y i j).val = thetaSeries t (U i*U j)) :
    seriesNet t g U x y (axis i + axis j) = 1 := by
  rw [axis_eq, axis_eq, seriesNet, value, basis_pair_scale g U x y hij,
      argument_add, basis_argument, basis_argument, ← hy, Units.inv_mul]

theorem series_double {t : PowerSeries R} (ht : t.constantCoeff = 0)
    (g : (PowerSeries R)ˣ) (U x : ι → (PowerSeries R)ˣ)
    (y : ι → ι → (PowerSeries R)ˣ) (i : ι) {γ c : PowerSeries R}
    (hg : g.val = γ * lambdaSeries t)
    (hi : (x i).val = thetaSeries t (U i)) (hc : (1-(U i).val)*c = 1) :
    seriesNet t g U x y (axis i + axis i) = γ^3 * dotSeries t (U i) c := by
  apply ext_cuts
  intro n
  let f := cut R n
  have hh : (unitMap f g).val = f γ * jacobi n (f t) := by
    rw [unitMap_val, hg, map_mul, cut_lambda ht]
  have hxi : (unitMap f (x i)).val =
      th n (f t) (unitMap f (U i)) := by
    rw [unitMap_val, hi, cut_theta ht]
  have hci : (1-(unitMap f (U i)).val) * f c = 1 := by
    rw [unitMap_val, ← map_one f, ← map_sub, ← map_mul, hc]
  have h := basis_double (cut_nilpotent t ht n) (unitMap f g) (unitMap f ∘ U)
    (unitMap f ∘ x) (fun j => unitMap f ∘ y j) i hh hxi hci
  dsimp only [f] at h
  rw [← cut_net ht] at h
  rw [axis_eq, map_mul, map_pow, cut_dot ht]
  exact h

def xInverse (t : PowerSeries R) (u : (PowerSeries R)ˣ) (X : PowerSeries R) :=
  (1-u.val)*(X-tailSeries t u)*(u⁻¹).val

lemma xInverse_spec {t X : PowerSeries R} {z : (PowerSeries R)ˣ}
    (hx : IsSeriesX t z X) : (1-z.val)*xInverse t z X = 1 := by
  rw [xInverse, ← mul_assoc, ← mul_assoc, ← pow_two, hx, Units.mul_inv]

lemma theta_unit {t X : PowerSeries R} (ht : t.constantCoeff = 0)
    {z : (PowerSeries R)ˣ} (hx : IsSeriesX t z X) : IsUnit (thetaSeries t z) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, theta_constant ht, ← map_one PowerSeries.constantCoeff,
      ← map_sub]
  exact IsUnit.map _ (isUnit_iff_exists_inv.mpr ⟨_, xInverse_spec hx⟩)


/-- The concrete theta expression is polarized on the generic fiber.
The common coordinate offset cancels. The coordinate hypothesis by itself
implies that theta is a unit at every nonzero argument. -/
theorem series_polarized {K : Type*} [Field K] (τ : PowerSeries R →+* K)
    {t : PowerSeries R} (ht : t.constantCoeff = 0)
    (g : (PowerSeries R)ˣ) (U x : ι → (PowerSeries R)ˣ)
    (y : ι → ι → (PowerSeries R)ˣ) (γ offset : PowerSeries R)
    (X : (ι → ℤ) → PowerSeries R)
    (hg : g.val = γ * lambdaSeries t)
    (hx : ∀ i, (x i).val = thetaSeries t (U i))
    (hy : ∀ i j, i < j → (y i j).val = thetaSeries t (U i * U j))
    (hX : ∀ v, v ≠ 0 → IsSeriesX t (argument v U) (X v)) :
    Polarized (τ ∘ seriesNet t g U x y) (fun v => τ (γ^2 * X v + offset)) (axes ι) where
  zero := by rw [Function.comp_apply, series_zero ht, map_zero]
  odd v := by rw [Function.comp_apply, Function.comp_apply, series_odd ht, map_neg]
  generic v hv := by
    have hunit : IsUnit (seriesNet t g U x y v) :=
      (thetaScale v g U x y).isUnit.mul (theta_unit ht (hX v hv))
    exact (hunit.map τ).ne_zero
  single s hs := by
    obtain ⟨i,rfl⟩ := hs
    rw [Function.comp_apply, series_single g U x y i (hx i), map_one]
  pair s hs u hu hd := by
    obtain ⟨i,rfl⟩ := hs
    obtain ⟨j,rfl⟩ := hu
    have hij : i ≠ j := fun h => hd (congrArg axis h)
    rw [Function.comp_apply]
    rcases lt_or_gt_of_ne hij with h|h
    · rw [series_pair g U x y h (hy i j h), map_one]
    · rw [add_comm, series_pair g U x y h (hy j i h), map_one]
  polar u v hu hv := by
    have h := series_polar ht g U x y u v hg (hX u hu) (hX v hv)
    dsimp only at h
    simp only [Function.comp_apply, ← map_mul, ← map_pow, ← map_sub]
    rw [h]
    congr 1
    ring

/-- A comparison principle for an independently specified candidate.

The candidate needs its generic two-point law, double values, and the
restricted shift identity. These hypotheses are not inferred from the
definition of a confluent determinant in this file. All the corresponding
identities on the theta side have been proved here.
-/
theorem series_comparison {K : Type*} [Field K] (τ : PowerSeries R →+* K)
    (hτ : Function.Injective τ)
    {t : PowerSeries R} (ht : t.constantCoeff = 0)
    (g : (PowerSeries R)ˣ) (U x : ι → (PowerSeries R)ˣ)
    (y : ι → ι → (PowerSeries R)ˣ) (γ offset : PowerSeries R)
    (X D : (ι → ℤ) → PowerSeries R)
    (hg : g.val = γ * lambdaSeries t)
    (hx : ∀ i, (x i).val = thetaSeries t (U i))
    (hy : ∀ i j, i < j → (y i j).val = thetaSeries t (U i * U j))
    (hX : ∀ v, v ≠ 0 → IsSeriesX t (argument v U) (X v))
    (hD : Polarized (τ ∘ D) (fun v => τ (γ^2 * X v + offset)) (axes ι))
    (hshift : ShiftIdentity (τ ∘ D) (axes ι))
    (hd : ∀ i, D (axis i + axis i) =
      γ^3 * dotSeries t (U i) (xInverse t (U i) (X (axis i)))) :
    seriesNet t g U x y = D := by
  have hdoub : ∀ s ∈ axes ι,
      (τ ∘ seriesNet t g U x y) (s+s) = (τ ∘ D) (s+s) := by
    rintro _ ⟨i,rfl⟩
    have haxis : axis i ≠ 0 := by
      intro h
      have h' := congrFun h i
      simp [axis] at h'
    have hxi := hX (axis i) haxis
    rw [axis_eq i, basis_argument, ← axis_eq i] at hxi
    rw [Function.comp_apply, Function.comp_apply, hd,
      series_double ht g U x y i hg (hx i) (xInverse_spec hxi)]
  have h := equal_of_shift hD
    (series_polarized τ ht g U x y γ offset X hg hx hy hX) hdoub axes_generate
    hshift (((series_full ht g U x y).map τ).shift (axes ι))
  funext v
  exact hτ (congrFun h v)

end SeriesNets
end Formal

#print axioms polarization
#print axioms riemann
#print axioms packet_exact
#print axioms residue_zero
#print axioms tateX_of_inverse
#print axioms tate_addition
#print axioms tate_addition_product
#print axioms regular_addition
#print axioms regular_diagonal
#print axioms tate_diagonal
#print axioms slope_identity
#print axioms slope_one
#print axioms net_ward
#print axioms net_polar
#print axioms net_double
#print axioms netLaw
#print axioms basis_double
#print axioms basis_pair_one
#print axioms shifted_polarization
#print axioms shifted_riemann
#print axioms shifted_cycle
#print axioms weight_shift
#print axioms net_shifted_ward

#print axioms cut_theta
#print axioms cut_lambda
#print axioms cut_tail
#print axioms cut_dot
#print axioms cut_net
#print axioms series_full
#print axioms series_polar
#print axioms series_double
#print axioms series_polarized
#print axioms series_comparison

end ECIdentity.TateAddition
