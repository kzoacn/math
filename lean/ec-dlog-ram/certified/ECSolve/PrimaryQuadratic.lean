import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# The affine quadratic algebra in odd characteristic

The shifted ordinate V = Y + (a₁ X + a₃) / 2 satisfies V² = H(X) with
4 H equal to the two-torsion polynomial. Every affine function has a
unique expression A + BV in this basis.
-/

noncomputable section
namespace ECSolve.Primary

open Polynomial WeierstrassCurve Affine CoordinateRing
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] {W : Affine K}

abbrev base (W : Affine K) : K[X] →+* W.CoordinateRing :=
  AdjoinRoot.of W.polynomial

theorem mk_const (A : K[X]) : mk W (C A) = base W A := rfl

def shift (W : Affine K) : K[X] := C (W.a₁ / 2) * X + C (W.a₃ / 2)

def cubic (W : Affine K) : K[X] :=
  X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ + (shift W) ^ 2

def ordinate (W : Affine K) : W.CoordinateRing := mk W Y + base W (shift W)

def part (W : Affine K) (A B : K[X]) : W.CoordinateRing :=
  base W A + base W B * ordinate W

theorem shift_bound (W : Affine K) : (shift W).natDegree ≤ 1 := by
  unfold shift
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (by simp)
  simp

theorem cubic_bound (W : Affine K) : (cubic W - X^3).natDegree ≤ 2 := by
  rw [show cubic W - X^3 = C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ + (shift W)^2 by
    unfold cubic
    ring]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by simp)
    exact natDegree_mul_le.trans (by simp)
  rw [natDegree_pow]
  exact (Nat.mul_le_mul_left 2 (shift_bound W)).trans (by decide)

theorem part_basis (W : Affine K) (A B : K[X]) :
    part W A B = (A + B * shift W) • (1 : W.CoordinateRing) + B • mk W Y := by
  simp only [part, ordinate, CoordinateRing.smul, mk_const, map_add, map_mul]
  ring

theorem exists_part (f : W.CoordinateRing) : ∃ A B, part W A B = f := by
  obtain ⟨A,B,rfl⟩ := exists_smul_basis_eq f
  exact ⟨A - B * shift W, B, by rw [part_basis, sub_add_cancel]⟩

theorem part_eq_zero {A B : K[X]} (h : part W A B = 0) : A = 0 ∧ B = 0 := by
  rw [part_basis] at h
  obtain ⟨ha,hb⟩ := smul_basis_eq_zero h
  exact ⟨by simpa [hb] using ha,hb⟩

theorem part_eq {A B D E : K[X]} (h : part W A B = part W D E) : A = D ∧ B = E := by
  have hz : part W (A-D) (B-E) = 0 := by
    rw [show part W (A-D) (B-E) = part W A B - part W D E by
      simp only [part,map_sub]
      ring,h,sub_self]
  exact ⟨sub_eq_zero.mp (part_eq_zero hz).1,sub_eq_zero.mp (part_eq_zero hz).2⟩

@[simp] theorem part_base (A : K[X]) : part W A 0 = base W A := by
  simp [part]

theorem base_injective (W : Affine K) : Function.Injective (base W) := by
  intro A B h
  rw [← part_base,← part_base B] at h
  exact (part_eq h).1

theorem base_mul_part (A B D : K[X]) :
    base W A * part W B D = part W (A*B) (A*D) := by
  simp only [part,map_mul]
  ring

theorem base_dvd {A B : K[X]} (h : base W A ∣ base W B) : A ∣ B := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨D,E,rfl⟩ := exists_part f
  rw [base_mul_part,← part_base B] at hf
  exact ⟨D,(part_eq hf).1⟩

/-- Pullback by the elliptic involution on the coordinate ring. -/
def conjugate (W : Affine K) : W.CoordinateRing →+* W.CoordinateRing :=
  AdjoinRoot.lift (base W) (mk W W.negPolynomial) <| by
    have e : mk W W.negPolynomial =
        eval₂ (base W) (AdjoinRoot.root W.polynomial) W.negPolynomial :=
      (AdjoinRoot.aeval_eq _).symm
    rw [e,← eval₂_comp,show W.polynomial.comp W.negPolynomial = W.polynomial by
      simp only [polynomial,negPolynomial,sub_comp,add_comp,pow_comp,mul_comp,C_comp,X_comp]
      ring]
    exact AdjoinRoot.eval₂_root W.polynomial

@[simp] theorem conjugate_base (A : K[X]) : conjugate W (base W A) = base W A :=
  AdjoinRoot.lift_of _

theorem conjugate_root : conjugate W (mk W Y) =
    -mk W Y - base W (C W.a₁ * X + C W.a₃) := by
  change conjugate W (AdjoinRoot.root W.polynomial) = _
  rw [conjugate,AdjoinRoot.lift_root,negPolynomial,map_sub,map_neg]
  rfl

theorem conjugate_ideal (W : Affine K) (x y : K) :
    Ideal.map (conjugate W) (XYIdeal W x (C y)) = XYIdeal W x (C (W.negY x y)) := by
  have hx : conjugate W (XClass W x) = XClass W x := conjugate_base _
  have hy : conjugate W (YClass W (C y)) =
      -(YClass W (C (W.negY x y)) + XClass W x * base W (C W.a₁)) := by
    simp only [YClass,XClass,negY,map_sub,map_neg,map_mul,map_add,mk_const,
      conjugate_root,conjugate_base]
    ring
  rw [XYIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,hx,hy,
    Ideal.span_pair_neg,Ideal.span_pair_add_left_mul]
  rfl

variable [NeZero (2 : K)]

theorem twice_shift (W : Affine K) :
    2 * shift W = C W.a₁ * X + C W.a₃ := by
  have h (a : K) : 2 * C (a / 2) = C a := by
    rw [← map_ofNat (C : K →+* K[X]) 2, ← map_mul, mul_div_cancel₀ _ (NeZero.ne (2:K))]
  rw [shift,mul_add,← mul_assoc,h,h]

theorem four_cubic (W : Affine K) :
    4 * cubic W = W.twoTorsionPolynomial.toPoly := by
  have h : 4 * (shift W)^2 = (C W.a₁ * X + C W.a₃)^2 := by
    rw [← twice_shift]
    ring
  simp only [cubic,twoTorsionPolynomial,Cubic.toPoly,b₂,b₄,b₆,map_add,map_mul,map_pow,map_ofNat]
  linear_combination h

theorem ordinate_sq (W : Affine K) : ordinate W ^ 2 = base W (cubic W) := by
  have h := smul_basis_mul_Y (W' := W) 0 1
  simp only [map_zero,one_smul,zero_add,one_mul,zero_sub,CoordinateRing.smul,mul_one,
    mk_const,← twice_shift,map_neg,map_mul,map_ofNat] at h
  rw [ordinate,cubic,map_add,map_pow]
  linear_combination h

theorem part_mul (A B D E : K[X]) :
    part W A B * part W D E = part W (A*D+cubic W*B*E) (A*E+B*D) := by
  simp only [part,map_add,map_mul]
  linear_combination base W B * base W E * ordinate_sq W

theorem conjugate_ordinate (W : Affine K) : conjugate W (ordinate W) = -ordinate W := by
  rw [ordinate,map_add,conjugate_root,conjugate_base,← twice_shift,map_mul,map_ofNat]
  ring

theorem conjugate_part (A B : K[X]) :
    conjugate W (part W A B) = part W A (-B) := by
  simp only [part,map_add,map_mul,map_neg,conjugate_base,conjugate_ordinate]
  ring

theorem part_norm (A B : K[X]) :
    part W A B * conjugate W (part W A B) = base W (A^2 - cubic W * B^2) := by
  rw [conjugate_part,part_mul,show A*(-B)+B*A=0 by ring,part_base]
  congr 1
  ring

end ECSolve.Primary
