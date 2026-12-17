import ECSolve.PaperNewtonNode
import Mathlib.RingTheory.Teichmuller
import Mathlib.FieldTheory.Finite.Basic

/-! Multiplicative lifting for digit representations. This avoids assuming
that the clearing denominator is invertible in the input field. -/
noncomputable section
namespace ECSolve.ShortBox.Teich
variable {K R : Type*} [Field K] [CommRing R] {p : ℕ}

abbrev ideal (R : Type*) [CommRing R] (p n : ℕ) :=
  (Ideal.span {(p:R)})^(n+1)
abbrev Tower (R : Type*) [CommRing R] (p n : ℕ) := R ⧸ ideal R p n

theorem congruent (n : ℕ) {x y : R} (h : (p:R) ∣ x-y) :
    Ideal.Quotient.mk (ideal R p n) (x^p^n) =
      Ideal.Quotient.mk (ideal R p n) (y^p^n) := by
  apply SModEq.idealQuotientMk.mp
  exact SModEq.pow_pow_add_one (Ideal.mem_span_singleton.mpr (dvd_refl _))
    (SModEq.sub_mem.mpr (Ideal.mem_span_singleton.mpr h)) n

structure Model (R K : Type*) [CommRing R] [Field K] (p : ℕ) where
  reduce : R →+* K
  lift : K → R
  section_eq : ∀ x, reduce (lift x) = x
  kernel : ∀ x, reduce x = 0 → (p:R) ∣ x

namespace Model
variable (M : Model R K p)

theorem same (n : ℕ) {x y : R} (h : M.reduce x = M.reduce y) :
    Ideal.Quotient.mk (ideal R p n) (x^p^n) =
      Ideal.Quotient.mk (ideal R p n) (y^p^n) :=
  congruent n (M.kernel _ (by rw [map_sub,h,sub_self]))

def sectionMap (hp : p ≠ 0) (n : ℕ) : K →*₀ Tower R p n where
  toFun x := Ideal.Quotient.mk (ideal R p n) ((M.lift x)^p^n)
  map_zero' := by
    rw [M.same n (show M.reduce (M.lift 0) = M.reduce 0 by simp [M.section_eq]),
      zero_pow (pow_ne_zero _ hp),map_zero]
  map_one' := by
    rw [M.same n (show M.reduce (M.lift 1) = M.reduce 1 by simp [M.section_eq]),one_pow,map_one]
  map_mul' x y := by
    rw [M.same n (show M.reduce (M.lift (x*y)) = M.reduce (M.lift x * M.lift y) by
      simp [M.section_eq]),mul_pow,map_mul]

theorem reduction [Fintype K] {d : ℕ} (hc : Fintype.card K = p^d) (b : ℕ) (x : K) :
    M.reduce (M.lift x ^ p^(d*b)) = x := by
  rw [map_pow,M.section_eq, pow_mul,← hc,FiniteField.pow_card_pow]

theorem divide [CharP K p] (hp : p.Prime) {D n : ℕ} (hD : 0 < D)
    (hn : D.factorization p ≤ n) (w y : R)
    (hw : Ideal.Quotient.mk (ideal R p n) w =
      D * Ideal.Quotient.mk (ideal R p n) y) :
    ∃ z : R, w = (↑p:R)^D.factorization p*z ∧
      M.reduce z / ((D / p^D.factorization p : ℕ) : K) = M.reduce y := by
  let b := D.factorization p
  let c := D / p^b
  have hc : (c:K) ≠ 0 := fun h => Nat.not_dvd_ordCompl hp hD.ne'
    ((CharP.cast_eq_zero_iff K p c).mp h)
  have hbc : (p:R)^b * c = D := by
    rw [← Nat.cast_pow,← Nat.cast_mul,show p^b*c = D from Nat.ordProj_mul_ordCompl_eq_self D p]
  rw [← map_natCast (Ideal.Quotient.mk (ideal R p n)) D,← map_mul,
    Ideal.Quotient.eq,ideal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hw
  obtain ⟨u,hu⟩ := hw
  refine ⟨c*y+(p:R)^((n-b)+1)*u,?_,?_⟩
  · rw [mul_add,← mul_assoc,hbc,← mul_assoc,← pow_add,
      show b+(n-b+1) = n+1 by unfold b; omega]
    exact (sub_eq_iff_eq_add'.mp hu)
  · rw [map_add,map_mul,map_natCast,map_mul,map_pow,map_natCast,CharP.cast_eq_zero K p,
      zero_pow (by omega),zero_mul,add_zero,mul_div_cancel_left₀ _ hc]

end Model
end ECSolve.ShortBox.Teich
