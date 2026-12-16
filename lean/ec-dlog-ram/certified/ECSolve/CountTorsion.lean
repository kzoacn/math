import ECSolve.CountMultiples
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A polynomial for the nonzero geometric torsion

For an integer prime to the characteristic, the denominator has positive
degree. Otherwise multiplication would be injective and induce an
injective polynomial of degree n² on an algebraically closed field.
Factoring each fibre once shows that such a polynomial has zero derivative.
-/

noncomputable section
namespace ECSolve.Count

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

variable {K : Type*} [Field K] {W : Affine K}

lemma Represents.same {x z : K} {P Q : W.Point}
    (hp : Represents x z P) (hq : Represents x z Q) :
    P = Q ∨ P = -Q := by
  by_cases hz : z = 0
  · exact Or.inl ((hp.zero_iff.mp hz).trans (hq.zero_iff.mp hz).symm)
  cases P with
  | zero => exact (hz ((represents_zero.mp hp).2)).elim
  | some u v h =>
    cases Q with
    | zero => exact (hz ((represents_zero.mp hq).2)).elim
    | some a b g =>
      apply Point.X_eq_iff.mp
      exact mul_left_cancel₀ hz ((represents_some h |>.mp hp).2.symm.trans
        (represents_some g |>.mp hq).2)

lemma noninjective_eval [IsAlgClosed K] {p : K[X]} (hd : 1 < p.natDegree)
    (hc : (p.natDegree : K) ≠ 0) : ¬ Function.Injective (fun x => p.eval x) := by
  intro hi
  have hp : p ≠ 0 := fun h => by simp [h] at hd
  have hder : derivative p = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro x
    obtain ⟨r,hr⟩ := (X_sub_C_dvd_sub_C_eval (p := p) (a := x))
    have hr0 : r ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hr
      have he := congrArg natDegree hr
      rw [natDegree_sub_C,natDegree_zero] at he
      omega
    have hdeg : 0 < r.natDegree := by
      have he := congrArg natDegree hr
      rw [natDegree_sub_C,natDegree_mul (X_sub_C_ne_zero x) hr0,natDegree_X_sub_C] at he
      omega
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_root r (natDegree_pos_iff_degree_pos.mp hdeg).ne'
    have hroot : r.eval y = 0 := hy
    have he := congrArg (Polynomial.eval y) hr
    rw [eval_sub,eval_C,eval_mul,hroot,mul_zero] at he
    have hxy : y = x := hi (sub_eq_zero.mp he)
    subst y
    have he := congrArg derivative hr
    rw [derivative_sub,derivative_C,sub_zero,derivative_mul,derivative_X_sub_C] at he
    simp [he,hroot]
  have hsucc : p.natDegree - 1 + 1 = p.natDegree := by omega
  have hcoef := coeff_derivative p (p.natDegree - 1)
  rw [hder,coeff_zero,← Nat.cast_add_one,hsucc,coeff_natDegree] at hcoef
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hc hcoef.symm

variable [DecidableEq K]

lemma Coord.Multiplies.den_ne {A : Coord K} {n : ℕ} (h : Coord.Multiplies W A n)
    (hn : 0 < n) : A.den ≠ 0 := by
  intro he
  have hh := h.good.num_degree_zero he
  rw [h.size] at hh
  exact (pow_ne_zero 2 hn.ne') hh

lemma Coord.Multiplies.den_pos [IsAlgClosed K] {A : Coord K} {n : ℕ}
    (h : Coord.Multiplies W A n) (hΔ : W.Δ ≠ 0)
    (hn : 1 < n) (hc : (n : K) ≠ 0) : 0 < A.den.natDegree := by
  by_contra! hz
  have hconst := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)
  have hne : ∀ x : K, A.den.eval x ≠ 0 := by
    intro x hx
    apply h.den_ne (by omega)
    rw [hconst,eval_C] at hx
    rw [hconst,hx,map_zero]
  let f := n • AddMonoidHom.id W.Point
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro (_ | ⟨x,y,hp⟩) he
    · rfl
    exact (hne x ((Represents.zero_iff (h.all hp)).mpr he)).elim
  have hd : 1 < A.num.natDegree := by rw [h.size]; exact one_lt_pow₀ hn (by decide)
  have hcast : (A.num.natDegree : K) ≠ 0 := by
    rw [h.size,Nat.cast_pow]
    exact pow_ne_zero _ hc
  apply noninjective_eval hd hcast
  intro x u he
  obtain ⟨y,hp⟩ := ordinate hΔ x
  obtain ⟨v,hq⟩ := ordinate hΔ u
  have ha := h.all hp
  have hb := h.all hq
  have hd : A.den.eval x = A.den.eval u := by rw [hconst,eval_C,eval_C]
  unfold At at ha hb
  change A.num.eval x = A.num.eval u at he
  rw [he,hd] at ha
  rcases ha.same hb with h₁ | h₁
  · exact (Point.some.inj (hi h₁)).1
  · have h₂ : f (Point.some _ _ hp) = f (-Point.some _ _ hq) := by
      rw [map_neg]
      exact h₁
    exact (Point.some.inj (hi h₂)).1

variable {L : Type*} [Field L] [Algebra K L]

omit [DecidableEq K] in
lemma smooth_base (hΔ : W.Δ ≠ 0) : (W.baseChange L).Δ ≠ 0 := by
  change (W.map (algebraMap K L)).Δ ≠ 0
  rw [map_Δ]
  simpa only [map_zero] using (algebraMap K L).injective.ne hΔ

omit [DecidableEq K] in
lemma multiple_size (hΔ : W.Δ ≠ 0) (n : ℕ) :
    (Coord.multiple W n).num.natDegree = n^2 ∧
      (Coord.multiple W n).den.natDegree ≤ n^2 := by
  classical
  let f := algebraMap K (AlgebraicClosure K)
  have h := Coord.multiple_ok (smooth_base (L := AlgebraicClosure K) hΔ) n
  have hu := h.size
  have hd := h.good.den_le
  rw [hu] at hd
  change (Coord.multiple (W.map f) n).num.natDegree = _ at hu
  change (Coord.multiple (W.map f) n).den.natDegree ≤ _ at hd
  rw [← Coord.map_multiple] at hu hd
  simpa only [Coord.map,natDegree_map] using And.intro hu hd

omit [DecidableEq K] in
lemma torsion_bounds (hΔ : W.Δ ≠ 0) {n : ℕ} (hn : 1 < n) (hc : (n : K) ≠ 0) :
    torsion W n ≠ 0 ∧ 0 < (torsion W n).natDegree ∧ (torsion W n).natDegree ≤ n^2 := by
  classical
  let f := algebraMap K (AlgebraicClosure K)
  have hu : (n : AlgebraicClosure K) ≠ 0 := by
    simpa only [map_natCast,map_zero] using f.injective.ne hc
  have h := Coord.multiple_ok (smooth_base (L := AlgebraicClosure K) hΔ) n
  have hd := h.den_pos (smooth_base hΔ) hn hu
  change 0 < (torsion (W.map f) n).natDegree at hd
  rw [← map_torsion,natDegree_map] at hd
  exact ⟨fun he => by simp [he] at hd,hd,(multiple_size hΔ n).2⟩

omit [DecidableEq K] in
lemma torsion_root [IsAlgClosed L] [DecidableEq L] (hΔ : W.Δ ≠ 0) (n : ℕ)
    {x y : L} (h : (W.baseChange L).toAffine.Nonsingular x y) :
    Polynomial.aeval x (torsion W n) = 0 ↔ n • Point.some x y h = 0 := by
  rw [aeval_def,← eval_map,map_torsion]
  exact Represents.zero_iff ((Coord.multiple_ok (smooth_base hΔ) n).all h)

end ECSolve.Count
