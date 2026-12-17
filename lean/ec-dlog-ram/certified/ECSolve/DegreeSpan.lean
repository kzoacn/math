import ECSolve.DegreeSystem
import ECSolve.ProjectDefs

/-!
# Reduction to squarefree ordinate monomials

An ordinate square is replaced using its own quadratic equation.
The coefficient of the linear term costs at most two units and the
constant term at most four, so the assigned weight never increases.
-/

namespace ECSolve.Degree.System

open Finset ECSolve.Height

variable {ι K R : Type*} [CommRing K] [CommRing R]

inductive Span (V : Vars ι K R) (d : ℕ) : R → Prop where
  | zero : Span V d 0
  | term (j : ℕ) (S : Finset ι) (h : j + 2*S.card ≤ d) :
      Span V d (V.t^j * ∏ i ∈ S, V.y i)
  | add {x y} : Span V d x → Span V d y → Span V d (x+y)
  | scale (a : K) {x} : Span V d x → Span V d (V.C a * x)

def Acts (V : Vars ι K R) (d : ℕ) (x : R) : Prop :=
  ∀ {m y}, Span V m y → Span V (d+m) (x*y)

def Quadratic (V : Vars ι K R) : Prop :=
  ∀ i, ∃ l n, Acts V 2 l ∧ Acts V 4 n ∧ V.y i ^ 2 + l * V.y i = n

variable {V : Vars ι K R} {d e : ℕ} {x y : R}

namespace Span

theorem mono (h : Span V d x) (hde : d ≤ e) : Span V e x := by
  induction h with
  | zero => exact zero
  | term j S hj => exact term j S (hj.trans hde)
  | add _ _ ih ik => exact ih.add ik
  | scale a _ ih => exact scale a ih

theorem sub (hx : Span V d x) (hy : Span V d y) : Span V d (x-y) := by
  simpa only [map_neg, map_one, neg_one_mul, sub_eq_add_neg] using hx.add (scale (-1) hy)

theorem one : Span V d 1 := by
  simpa only [pow_zero, prod_empty, one_mul] using
    term (V := V) (d := d) 0 ∅ (Nat.zero_le _)

theorem mul_param (h : Span V d x) : Span V (1+d) (V.t*x) := by
  induction h with
  | zero => rw [mul_zero]; exact zero
  | term j S hj =>
    rw [← mul_assoc, ← pow_succ']
    exact term _ _ (by omega)
  | add _ _ ih ik => rw [mul_add]; exact ih.add ik
  | scale a _ ih => rw [mul_left_comm]; exact scale a ih

theorem mul_ord_term (hQ : Quadratic V) (i : ι) (j : ℕ) (S : Finset ι)
    (hj : j + 2*S.card ≤ d) :
    Span V (2+d) (V.y i * (V.t^j * ∏ l ∈ S, V.y l)) := by
  classical
  by_cases hi : i ∈ S
  · obtain ⟨l,n,hl,hn,he⟩ := hQ i
    have hc := card_erase_add_one hi
    have h₁ := hn (term (V := V) (d := j + 2*(S.erase i).card) j (S.erase i) le_rfl)
    have h₂ := hl (term (V := V) (d := d) j S hj)
    have ha : V.y i * (V.t^j * ∏ m ∈ S, V.y m) =
        n * (V.t^j * ∏ m ∈ S.erase i, V.y m) - l * (V.t^j * ∏ m ∈ S, V.y m) := by
      rw [← he, ← mul_prod_erase S V.y hi]
      ring
    rw [ha]
    exact (h₁.mono (by omega : 4 + (j + 2*(S.erase i).card) ≤ 2+d)).sub h₂
  rw [mul_left_comm, ← prod_insert hi]
  exact term _ _ (by rw [card_insert_of_notMem hi]; omega)

theorem mul_ord (hQ : Quadratic V) (i : ι) (h : Span V d x) :
    Span V (2+d) (V.y i*x) := by
  induction h with
  | zero => rw [mul_zero]; exact zero
  | term j S hj => exact mul_ord_term hQ i j S hj
  | add _ _ ih ik => rw [mul_add]; exact ih.add ik
  | scale a _ ih => rw [mul_left_comm]; exact scale a ih

theorem of_poly (hQ : Quadratic V) (h : Poly V d x) : Span V d x := by
  have hact : Acts V d x := by
    induction h with
    | const a =>
      intro m y hy
      rw [zero_add]
      exact scale a hy
    | param => exact fun hy => hy.mul_param
    | ord i => exact fun hy => mul_ord hQ i hy
    | add _ _ ih ik =>
      intro m y hy
      rw [add_mul]
      exact (ih hy).add (ik hy)
    | neg _ ih =>
      intro m y hy
      simpa only [map_neg, map_one, neg_mul, one_mul] using scale (-1) (ih hy)
    | mul _ _ ih ik =>
      intro m y hy
      rw [mul_assoc, add_assoc]
      exact ih (ik hy)
    | mono _ hde ih =>
      intro m y hy
      exact (ih hy).mono (Nat.add_le_add_right hde _)
  simpa only [add_zero, mul_one] using hact (one (d := 0))

end Span

namespace Acts

theorem mul (hx : Acts V d x) (hy : Acts V e y) : Acts V (d+e) (x*y) := by
  intro m z hz
  rw [mul_assoc, add_assoc]
  exact hx (hy hz)

theorem param_pow (j : ℕ) : Acts V j (V.t^j) := by
  induction j with
  | zero =>
    intro m z hz
    rw [zero_add, pow_zero, one_mul]
    exact hz
  | succ j ih =>
    rw [pow_succ]
    exact ih.mul (fun hz => hz.mul_param)

theorem sum {α : Type*} {s : Finset α} {w : α → R} (h : ∀ i ∈ s, Acts V d (w i)) :
    Acts V d (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m z _
    rw [sum_empty, zero_mul]
    exact Span.zero
  | insert i s hi ih =>
    intro m z hz
    rw [sum_insert hi, add_mul]
    exact (h i (mem_insert_self ..) hz).add (ih (fun a ha => h a (mem_insert_of_mem ha)) hz)

theorem linear (d : ℕ) (c : ℕ → K) :
    Acts V d (∑ j ∈ range (d+1), V.C (c j) * V.t^j) := by
  apply sum
  intro i hi m y hy
  rw [mul_assoc]
  exact Span.scale _ ((param_pow i hy).mono
    (Nat.add_le_add_right (Nat.le_of_lt_succ (mem_range.mp hi)) _))

end Acts

end ECSolve.Degree.System
