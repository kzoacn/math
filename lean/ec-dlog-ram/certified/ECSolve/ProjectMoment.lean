import ECSolve.ProjectDefs

/-!
# Polynomial moments for a pair of branches

The first two moments are values of the linear Lagrange basis. The
quadratic equation gives a two-step recurrence over the polynomial
ring, increasing the degree by at most two per power.
-/

noncomputable section
namespace ECSolve.Project
open Finset PowerSeries

variable {ι K : Type*} [Field K]

/-- A single bounded polynomial gives both the series and the value at one. -/
def Represents (d : ℕ) (x : K⟦X⟧) (a : K) : Prop :=
  ∃ p : Polynomial K, p.natDegree ≤ d ∧ x = (p : K⟦X⟧) ∧ p.eval 1 = a

namespace Represents
variable {d e : ℕ} {x y : K⟦X⟧} {a b : K}

theorem poly {p : Polynomial K} (hp : p.natDegree ≤ d) :
    Represents d (p : K⟦X⟧) (p.eval 1) := ⟨p,hp,rfl,rfl⟩

theorem const (a : K) : Represents 0 (C a) a :=
  ⟨Polynomial.C a, (Polynomial.natDegree_C a).le,
    (Polynomial.coe_C a).symm, Polynomial.eval_C⟩

theorem param : Represents 1 (X : K⟦X⟧) 1 :=
  ⟨Polynomial.X, Polynomial.natDegree_X.le, Polynomial.coe_X.symm, Polynomial.eval_X⟩

theorem one : Represents 0 (1 : K⟦X⟧) 1 := by simpa using (const (1 : K))

theorem mono (hx : Represents d x a) (he : d ≤ e) : Represents e x a := by
  obtain ⟨p,hp,hx,ha⟩ := hx
  exact ⟨p,hp.trans he,hx,ha⟩

theorem add (hx : Represents d x a) (hy : Represents d y b) :
    Represents d (x+y) (a+b) := by
  obtain ⟨p,hp,rfl,rfl⟩ := hx
  obtain ⟨q,hq,rfl,rfl⟩ := hy
  exact ⟨p+q,(Polynomial.natDegree_add_le p q).trans (max_le hp hq),
    (Polynomial.coe_add p q).symm, Polynomial.eval_add⟩

theorem neg (hx : Represents d x a) : Represents d (-x) (-a) := by
  obtain ⟨p,hp,rfl,rfl⟩ := hx
  exact ⟨-p, (Polynomial.natDegree_neg p).trans_le hp,
    (Polynomial.coe_neg p).symm, Polynomial.eval_neg p 1⟩

theorem sub (hx : Represents d x a) (hy : Represents d y b) :
    Represents d (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem mul (hx : Represents d x a) (hy : Represents e y b) :
    Represents (d+e) (x*y) (a*b) := by
  obtain ⟨p,hp,rfl,rfl⟩ := hx
  obtain ⟨q,hq,rfl,rfl⟩ := hy
  exact ⟨p*q, Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq),
    (Polynomial.coe_mul p q).symm, Polynomial.eval_mul⟩

theorem prod {s : Finset ι} {f : ι → K⟦X⟧} {g : ι → K} {c : ι → ℕ}
    (hf : ∀ i ∈ s, Represents (c i) (f i) (g i)) :
    Represents (∑ i ∈ s, c i) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,sum_empty]; exact one
  | insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,sum_insert ha]
    exact (hf a (mem_insert_self ..)).mul (ih (fun i hi => hf i (mem_insert_of_mem hi)))

end Represents

variable (y₀ : ι → K) (Y : ι → Bool → K⟦X⟧)

def moment (i : ι) (n : ℕ) : K⟦X⟧ := ∑ b, basis y₀ Y i b * Y i b ^ n

namespace Valid
variable {y₀ Y} {L N : ι → Polynomial K} (h : Valid y₀ Y L N)
include h

theorem cancel (i : ι) : (Y i true - Y i false) * (Y i true - Y i false)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (PowerSeries.isUnit_iff_constantCoeff.mp (h.unit i)).ne_zero

theorem moment_zero (i : ι) : moment y₀ Y i 0 = 1 := by
  rw [moment, Fintype.sum_bool, pow_zero, pow_zero, mul_one, mul_one]
  calc
    _ = (Y i true - Y i false) * (Y i true - Y i false)⁻¹ := by simp [basis]; ring
    _ = _ := h.cancel i

theorem moment_one (i : ι) : moment y₀ Y i 1 = C (y₀ i) := by
  rw [moment, Fintype.sum_bool, pow_one, pow_one]
  calc
    _ = C (y₀ i) * ((Y i true - Y i false) * (Y i true - Y i false)⁻¹) := by
      simp [basis]
      ring
    _ = _ := by rw [h.cancel, mul_one]

theorem moment_step (i : ι) (n : ℕ) :
    moment y₀ Y i (n+2) = (N i : K⟦X⟧) * moment y₀ Y i n -
      (L i : K⟦X⟧) * moment y₀ Y i (n+1) := by
  simp only [moment, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [pow_add, pow_succ (Y i b) n, ← h.branch i b]
  ring

theorem moment_represents (i : ι) (n : ℕ) :
    Represents (2*n) (moment y₀ Y i n) (y₀ i ^ n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [h.moment_zero,pow_zero,Nat.mul_zero]; exact Represents.one
  | one =>
    rw [h.moment_one,pow_one]
    exact (Represents.const _).mono (Nat.zero_le _)
  | more n hn hm =>
    have he : y₀ i ^ (n+2) = (N i).eval 1 * y₀ i ^ n - (L i).eval 1 * y₀ i ^ (n+1) := by
      rw [pow_add, pow_succ (y₀ i) n, ← h.base i]
      ring
    rw [h.moment_step,he]
    exact (((Represents.poly (h.degN i)).mul hn).mono (by omega)).sub
      (((Represents.poly (h.degL i)).mul hm).mono (by omega))

end Valid
end ECSolve.Project
