/-
Adapted from Kaiyi Zhang’s binary-dlog project, kzoacn/math commit
c2c6968e5acc5d9d74a7b25863c8f4e8d6e1413d.
BinaryTwo.Synthetic, BinaryTwo.Dense, BinaryCircle.VectorReduction.

MIT License

Copyright (c) 2026 Kaiyi Zhang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision

namespace ECSolve.TraceCRT

/- BinaryTwo.Synthetic -/

namespace BinaryTwo.Synthetic

open Polynomial

variable {K : Type*} [Field K]

/-- The polynomial interpretation is used only in the proof. -/
noncomputable def poly : List K → K[X]
  | [] => 0
  | c :: cs => C c + X * poly cs

theorem coeff_poly (cs : List K) (i : ℕ) :
    (poly cs).coeff i = (cs[i]?).getD 0 := by
  induction cs generalizing i with
  | nil => simp [poly]
  | cons c cs ih =>
    cases i with
    | zero => simp [poly]
    | succ i => simp [poly,coeff_X_mul,ih]

end BinaryTwo.Synthetic

/- BinaryTwo.Dense -/

/-!
# Polynomial arithmetic on coefficient lists

The executable operations use ascending lists. Long division and the
Euclidean algorithm have fuel bounded by the degree of the first
argument plus one. The final truncation removes padding after every
remainder. The polynomial interpretation occurs only in proofs.
-/

namespace BinaryTwo.Dense

open Polynomial Synthetic

variable {K : Type*} [Field K]

def add : List K → List K → List K
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b)::add as bs

def scale (a : K) (bs : List K) := bs.map (a*·)

def mul : List K → List K → List K
  | [], _ => []
  | a::as, bs => add (scale a bs) (0::mul as bs)

def mon (n : ℕ) (a : K) := List.replicate n (0:K) ++ [a]

theorem add_spec (a b : List K) : poly (add a b) = poly a + poly b := by
  induction a generalizing b with
  | nil => simp [add,poly]
  | cons t a ih =>
    cases b with
    | nil => simp [add,poly]
    | cons u b => rw [add,poly,poly,poly,ih,map_add]; ring

theorem scale_spec (a : K) (bs : List K) : poly (scale a bs) = C a * poly bs := by
  induction bs with
  | nil => simp [scale,poly]
  | cons u bs ih =>
    change poly (a*u::scale a bs) = _
    rw [poly,poly,ih,map_mul]
    ring

theorem mul_spec (a b : List K) : poly (mul a b) = poly a * poly b := by
  induction a with
  | nil => simp [poly,mul]
  | cons t a ih =>
    rw [mul,add_spec,scale_spec,poly,poly,ih]
    simp
    ring

theorem shift_spec (n : ℕ) (a : List K) : poly (List.replicate n (0:K) ++ a) = X^n * poly a := by
  induction n with
  | zero => simp
  | succ i ih => rw [List.replicate_succ,List.cons_append,poly,ih,pow_succ']; simp [mul_assoc]

theorem mon_spec (n : ℕ) (a : K) : poly (mon n a) = C a * X^n := by
  rw [mon,shift_spec,poly,poly,mul_zero,add_zero,mul_comm]

theorem add_length (a b : List K) : (add a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [add]
  | cons t a ih =>
    cases b with
    | nil => simp [add]
    | cons u b => simp [add,ih]

theorem mul_length (a b : List K) : (mul a b).length ≤ a.length + b.length := by
  induction a with
  | nil => simp [mul]
  | cons t a ih => simp [mul,add_length,scale]; omega

variable [DecidableEq K]

/-- Degree and leading coefficient, with (0,0) for a zero polynomial. -/
def top : List K → ℕ × K
  | [] => (0,0)
  | c::cs =>
    let t := top cs
    if t.2 = 0 then (0,c) else (t.1+1,t.2)

theorem top_spec (a : List K) : top a = ((poly a).natDegree,(poly a).leadingCoeff) := by
  induction a with
  | nil => simp [top,poly]
  | cons t a ih =>
    rw [top,ih,poly]
    by_cases h : poly a = 0
    · simp [h]
    have hlt : (C t).natDegree < (X * poly a).natDegree := by
      rw [natDegree_C,natDegree_X_mul h]
      omega
    simp only [leadingCoeff_eq_zero,h,if_false,natDegree_add_eq_right_of_natDegree_lt hlt,
      leadingCoeff_add_of_degree_lt (degree_lt_degree hlt),natDegree_X_mul h,
      leadingCoeff_mul,leadingCoeff_X,one_mul]

def trim (a : List K) := a.take ((top a).1+1)

theorem trim_spec (a : List K) : poly (trim a) = poly a := by
  ext i
  rw [trim,coeff_poly,List.getElem?_take,top_spec]
  by_cases h : i < (poly a).natDegree+1
  · rw [if_pos h,coeff_poly]
  rw [if_neg h,coeff_eq_zero_of_natDegree_lt (by omega)]
  rfl

theorem trim_length (a : List K) : (trim a).length ≤ (poly a).natDegree+1 := by
  rw [trim,List.length_take,top_spec]
  exact min_le_left _ _

/-- Subtract a shifted multiple cancelling the leading coefficient. -/
def step (a b : List K) : List K :=
  let u := top a
  let v := top b
  add a (List.replicate (u.1-v.1) (0:K) ++ scale (-(u.2/v.2)) (trim b))

theorem step_spec (a b : List K) :
    poly (step a b) = poly a - C ((poly a).leadingCoeff/(poly b).leadingCoeff) *
      X^((poly a).natDegree-(poly b).natDegree) * poly b := by
  simp only [step,top_spec,add_spec,shift_spec,scale_spec,trim_spec,map_neg]
  ring

theorem step_drop (a b : List K) (ha : poly a ≠ 0) (hb : poly b ≠ 0)
    (h : (poly b).natDegree ≤ (poly a).natDegree) :
    (poly (step a b)).degree < (poly a).degree := by
  let u := (poly a).leadingCoeff/(poly b).leadingCoeff
  have hu : u ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr ha) (leadingCoeff_ne_zero.mpr hb)
  have hn : C u * X^((poly a).natDegree-(poly b).natDegree) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hu) (pow_ne_zero _ X_ne_zero)
  rw [step_spec]
  refine degree_sub_lt ?_ ha ?_
  · rw [degree_eq_natDegree ha,degree_eq_natDegree (mul_ne_zero hn hb),natDegree_mul hn hb,
        natDegree_C_mul hu,natDegree_X_pow,Nat.sub_add_cancel h]
  rw [leadingCoeff_mul,leadingCoeff_C_mul_X_pow,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hb)]

theorem step_mod (a b : List K) : poly (step a b) % poly b = poly a % poly b := by
  symm
  apply mod_eq_of_dvd_sub
  rw [step_spec,sub_sub_cancel]
  exact dvd_mul_left _ _

def remAux : ℕ → List K → List K → List K
  | 0, a, _ => a
  | i+1, a, b =>
    let u := top a
    let v := top b
    if u.2 = 0 ∨ v.2 = 0 ∨ u.1 < v.1 then a else remAux i (step a b) b

def rem (a b : List K) := trim (remAux ((top a).1+1) a b)

private theorem remAux_spec (a b : List K) (n : ℕ)
    (hn : poly a = 0 ∨ (poly a).natDegree < n) :
    poly (remAux n a b) = poly a % poly b := by
  induction n generalizing a with
  | zero =>
    have ha := hn.resolve_right (by omega)
    rw [remAux,ha,EuclideanDomain.zero_mod]
  | succ n ih =>
    simp only [remAux,top_spec,leadingCoeff_eq_zero]
    split
    · rename_i h
      rcases h with h|h|h
      · rw [h,EuclideanDomain.zero_mod]
      · rw [h,EuclideanDomain.mod_zero]
      · have hb : poly b ≠ 0 := by intro he; simp [he] at h
        exact ((mod_eq_self_iff hb).mpr (degree_lt_degree h)).symm
    rename_i h
    push Not at h
    rw [ih,step_mod]
    by_cases hz : poly (step a b) = 0
    · exact Or.inl hz
    have hlt := natDegree_lt_natDegree hz (step_drop a b h.1 h.2.1 h.2.2)
    have := hn.resolve_left h.1
    exact Or.inr (by omega)

theorem rem_spec (a b : List K) : poly (rem a b) = poly a % poly b := by
  rw [rem,trim_spec,remAux_spec]
  exact Or.inr (by rw [top_spec]; exact Nat.lt_succ_self _)

theorem rem_length (a b : List K) :
    (rem a b).length ≤ (poly a % poly b).natDegree+1 := by
  unfold rem
  apply (trim_length _).trans
  rw [remAux_spec]
  exact Or.inr (by rw [top_spec]; exact Nat.lt_succ_self _)

def gcdAux : ℕ → List K → List K → List K
  | 0, _, b => b
  | i+1, a, b => if (top a).2 = 0 then b else gcdAux i (rem b a) a

def gcd (a b : List K) := trim (gcdAux ((top a).1+1) a b)

private theorem gcdAux_spec (a b : List K) (n : ℕ)
    (hn : poly a = 0 ∨ (poly a).natDegree < n) :
    poly (gcdAux n a b) = EuclideanDomain.gcd (poly a) (poly b) := by
  induction n generalizing a b with
  | zero =>
    have ha := hn.resolve_right (by omega)
    rw [gcdAux,ha,EuclideanDomain.gcd_zero_left]
  | succ n ih =>
    simp only [gcdAux,top_spec,leadingCoeff_eq_zero]
    split
    · rename_i h
      rw [h,EuclideanDomain.gcd_zero_left]
    rename_i h
    rw [ih,rem_spec,← EuclideanDomain.gcd_val]
    rw [rem_spec]
    by_cases hz : poly b % poly a = 0
    · exact Or.inl hz
    have hlt := natDegree_lt_natDegree hz (degree_mod_lt (poly b) h)
    have := hn.resolve_left h
    exact Or.inr (by omega)

theorem gcd_spec (a b : List K) : poly (gcd a b) = EuclideanDomain.gcd (poly a) (poly b) := by
  rw [gcd,trim_spec,gcdAux_spec]
  exact Or.inr (by rw [top_spec]; exact Nat.lt_succ_self _)

theorem gcd_length (a b : List K) :
    (gcd a b).length ≤ (EuclideanDomain.gcd (poly a) (poly b)).natDegree+1 := by
  unfold gcd
  apply (trim_length _).trans
  rw [gcdAux_spec]
  exact Or.inr (by rw [top_spec]; exact Nat.lt_succ_self _)

end BinaryTwo.Dense

/- BinaryCircle.VectorReduction -/

/-!
# Division-free reduction in a monic polynomial basis

A modulus of degree d can be truncated once to d+1 coefficients.
Every cancellation then uses the leading coefficient of the dividend
directly. These definitions specialize the existing dense long
division, removing all coefficient-field divisions from multiplication.
-/

namespace BinaryCircle.VectorField.Reduction

open Polynomial BinaryTwo BinaryTwo.Synthetic

variable {k : Type*} [Field k]

def step (a b : List k) (d : ℕ) (u : ℕ × k) : List k :=
  Dense.add a (List.replicate (u.1-d) 0 ++ Dense.scale (-u.2) b)

variable [DecidableEq k]

def aux : ℕ → List k → List k → ℕ → List k
  | 0, a, _, _ => a
  | n+1, a, b, d =>
    let u := Dense.top a
    if u.2 = 0 ∨ u.1 < d then a else aux n (step a b d u) b d

def rem (a cs : List k) (d : ℕ) : List k :=
  Dense.trim (aux ((Dense.top a).1+1) a (cs.take (d+1)) d)

variable {cs : List k} {d : ℕ}

theorem step_eq (hm : (poly cs).Monic) (hd : (poly cs).natDegree = d) (a : List k) :
    step a (cs.take (d+1)) d (Dense.top a) = Dense.step a cs := by
  change (poly cs).leadingCoeff = 1 at hm
  simp [step,Dense.step,Dense.trim,Dense.top_spec,hm,hd]

theorem aux_eq (hm : (poly cs).Monic) (hd : (poly cs).natDegree = d) (n : ℕ) (a : List k) :
    aux n a (cs.take (d+1)) d = Dense.remAux n a cs := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [aux,Dense.remAux]
    dsimp only
    rw [step_eq hm hd,ih,Dense.top_spec cs]
    change (poly cs).leadingCoeff = 1 at hm
    simp [hm,hd]

theorem rem_spec (hm : (poly cs).Monic) (hd : (poly cs).natDegree = d) (a : List k) :
    poly (rem a cs d) = poly a % poly cs := by
  rw [rem,aux_eq hm hd]
  exact Dense.rem_spec _ _

end BinaryCircle.VectorField.Reduction

end ECSolve.TraceCRT
