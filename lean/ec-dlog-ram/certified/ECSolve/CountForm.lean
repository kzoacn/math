import ECSolve.CountPoint

/-!
# Polynomial representatives and the degree at infinity

A pair whose numerator has strictly larger degree than the denominator
takes infinity to infinity. The zero endomorphism uses the pair (1, 0).
-/

noncomputable section
namespace ECSolve.Count

open Polynomial WeierstrassCurve WeierstrassCurve.Affine Filter

structure Coord (K : Type*) [Field K] where
  num : K[X]
  den : K[X]

namespace Coord

variable {K : Type*} [Field K] {W : Affine K}

def origin : Coord K := ⟨1,0⟩
def input : Coord K := ⟨X,1⟩

structure Good (A : Coord K) : Prop where
  pole : A.den.degree < A.num.degree
  cop : IsCoprime A.num A.den

def At (A : Coord K) (x : K) (P : W.Point) : Prop :=
  Represents (A.num.eval x) (A.den.eval x) P

lemma good_origin : Good (origin : Coord K) :=
  ⟨by simp [origin],⟨1,0,by simp [origin]⟩⟩

lemma good_input : Good (input : Coord K) :=
  ⟨by simp [input],⟨0,1,by simp [input]⟩⟩

lemma origin_at (x : K) : At origin x (0 : W.Point) := by simp [At,origin]

lemma input_at {x y : K} (h : W.Nonsingular x y) :
    At input x (.some x y h) := by simp [At,input]

lemma At.neg {A : Coord K} {P : W.Point} {x : K} (h : A.At x P) : A.At x (-P) :=
  Represents.neg h

lemma Good.num_ne {A : Coord K} (h : A.Good) : A.num ≠ 0 :=
  degree_ne_bot.mp (ne_bot_of_gt h.pole)

lemma Good.den_le {A : Coord K} (h : A.Good) : A.den.natDegree ≤ A.num.natDegree :=
  natDegree_le_natDegree h.pole.le

lemma Good.den_lt {A : Coord K} (h : A.Good) (hn : A.den ≠ 0) :
    A.den.natDegree < A.num.natDegree :=
  natDegree_lt_natDegree hn h.pole

lemma Good.den_eq_zero {A : Coord K} (h : A.Good) (hn : A.num.natDegree = 0) :
    A.den = 0 := by
  by_contra hd
  have e := h.den_lt hd
  omega

lemma Good.num_degree_zero {A : Coord K} (h : A.Good) (hd : A.den = 0) :
    A.num.natDegree = 0 := by
  have hunit : IsUnit A.num := h.cop.isUnit_of_dvd (hd ▸ dvd_zero _)
  have he := Polynomial.isUnit_iff_degree_eq_zero.mp hunit
  rw [degree_eq_natDegree h.num_ne] at he
  simpa using he

def prod (W : Affine K) (A B : Coord K) : K[X] :=
  k₁₁ (W.map C) A.num A.den B.num B.den

def middle (W : Affine K) (A B : Coord K) : K[X] :=
  k₁₂ (W.map C) A.num A.den B.num B.den

def last (A B : Coord K) : K[X] :=
  k₂₂ A.num A.den B.num B.den

@[simp] lemma eval_prod (W : Affine K) (A B : Coord K) (x : K) :
    (prod W A B).eval x =
      k₁₁ W (A.num.eval x) (A.den.eval x) (B.num.eval x) (B.den.eval x) := by
  simp [prod,k₁₁]

@[simp] lemma eval_middle (W : Affine K) (A B : Coord K) (x : K) :
    (middle W A B).eval x =
      k₁₂ W (A.num.eval x) (A.den.eval x) (B.num.eval x) (B.den.eval x) := by
  simp [middle,k₁₂]

@[simp] lemma eval_last (A B : Coord K) (x : K) :
    (last A B).eval x =
      k₂₂ (A.num.eval x) (A.den.eval x) (B.num.eval x) (B.den.eval x) := by
  simp [last,k₂₂]

section Degree

variable {p q : K[X]} {n m : WithBot ℕ}

lemma add_lt (h : p.degree < n) (g : q.degree < n) : (p+q).degree < n :=
  (degree_add_le ..).trans_lt (max_lt h g)

lemma sub_lt (h : p.degree < n) (g : q.degree < n) : (p-q).degree < n :=
  (degree_sub_le ..).trans_lt (max_lt h g)

lemma mul_lt (h : p.degree ≤ n) (g : q.degree < m) (hn : n ≠ ⊥) :
    (p*q).degree < n+m := by
  rw [degree_mul]
  exact (add_le_add_left h _).trans_lt (WithBot.add_lt_add_left hn g)

lemma mul_lt' (h : p.degree < n) (g : q.degree ≤ m) (hm : m ≠ ⊥) :
    (p*q).degree < n+m := by
  rw [mul_comm,add_comm]
  exact mul_lt g h hm

lemma const_mul_le (a : K) (h : p.degree ≤ n) : (C a*p).degree ≤ n := by
  rw [degree_mul]
  simpa only [zero_add] using add_le_add (degree_C_le (a := a)) h

lemma const_mul_lt (a : K) (h : p.degree < n) : (C a*p).degree < n :=
  (const_mul_le a le_rfl).trans_lt h

variable {A B : Coord K}

/-- Total degree before division by the known difference. -/
def total (A B : Coord K) := (A.num * B.num).degree

lemma total_ne (h : A.Good) (g : B.Good) : total A B ≠ ⊥ :=
  degree_ne_bot.mpr (mul_ne_zero h.num_ne g.num_ne)

lemma mixed_lt (h : A.Good) (g : B.Good) :
    (A.num*B.den + A.den*B.num).degree < total A B := by
  rw [total,degree_mul]
  exact add_lt (mul_lt le_rfl g.pole (degree_ne_bot.mpr h.num_ne))
    (mul_lt' h.pole le_rfl (degree_ne_bot.mpr g.num_ne))

lemma lower_lt (h : A.Good) (g : B.Good) :
    (A.den*B.den).degree < total A B := by
  rw [total,degree_mul (p := A.num)]
  exact mul_lt h.pole.le g.pole (degree_ne_bot.mpr h.num_ne)

lemma degree_prod (W : Affine K) (h : A.Good) (g : B.Good) :
    (prod W A B).degree = total A B + total A B := by
  let d := total A B
  have hd := total_ne h g
  have hx : (A.num*B.num).degree ≤ d := le_rfl
  have hm := mixed_lt h g
  have hz := lower_lt h g
  have h₁ := mul_lt (const_mul_le W.b₄ hx) hz hd
  have h₂ := mul_lt (const_mul_le W.b₆ hm.le) hz hd
  have h₃ := const_mul_lt W.b₈ (mul_lt hz.le hz hd)
  have h₀ : ((A.num*B.num)^2).degree = d+d := by rw [sq,degree_mul]; rfl
  unfold prod k₁₁
  rw [map_b₄,map_b₆,map_b₈,sq (A.den * B.den)]
  rw [degree_sub_eq_left_of_degree_lt,degree_sub_eq_left_of_degree_lt,
    degree_sub_eq_left_of_degree_lt,h₀]
  · exact h₁.trans_eq h₀.symm
  · rw [degree_sub_eq_left_of_degree_lt (h₁.trans_eq h₀.symm),h₀]
    exact h₂
  · rw [degree_sub_eq_left_of_degree_lt,degree_sub_eq_left_of_degree_lt
      (h₁.trans_eq h₀.symm),h₀]
    · exact h₃
    · rw [degree_sub_eq_left_of_degree_lt (h₁.trans_eq h₀.symm),h₀]
      exact h₂

lemma degree_middle (W : Affine K) (h : A.Good) (g : B.Good) :
    (middle W A B).degree < total A B + total A B := by
  have hd := total_ne h g
  have hx : (A.num*B.num).degree ≤ total A B := le_rfl
  have hm := mixed_lt h g
  have hz := lower_lt h g
  unfold middle k₁₂
  rw [map_b₂,map_b₄,map_b₆,← C_ofNat 2,sq]
  exact add_lt (add_lt (add_lt (mul_lt (const_mul_le 2 hx) hm hd)
    (mul_lt (const_mul_le W.b₂ hx) hz hd)) (mul_lt (const_mul_le W.b₄ hm.le) hz hd))
    (const_mul_lt W.b₆ (mul_lt hz.le hz hd))

lemma degree_last (h : A.Good) (g : B.Good) :
    (last A B).degree < total A B + total A B := by
  have hu : (A.num*B.den - A.den*B.num).degree < total A B := by
    rw [total,degree_mul]
    exact sub_lt (mul_lt le_rfl g.pole (degree_ne_bot.mpr h.num_ne))
      (mul_lt' h.pole le_rfl (degree_ne_bot.mpr g.num_ne))
  rw [last,k₂₂,sq]
  exact mul_lt hu.le hu (total_ne h g)

lemma prod_ne (W : Affine K) (h : A.Good) (g : B.Good) : prod W A B ≠ 0 :=
  degree_ne_bot.mp (ne_bot_of_gt ((degree_middle W h g).trans_eq (degree_prod W h g).symm))

lemma natDegree_prod (W : Affine K) (h : A.Good) (g : B.Good) :
    (prod W A B).natDegree = 2 * (A.num.natDegree + B.num.natDegree) := by
  have hh := degree_prod W h g
  rw [total,degree_eq_natDegree (prod_ne W h g),degree_eq_natDegree (mul_ne_zero h.num_ne g.num_ne),
    natDegree_mul h.num_ne g.num_ne,← Nat.cast_add] at hh
  rw [two_mul]
  exact Nat.cast_injective hh

end Degree

end Coord
end ECSolve.Count
