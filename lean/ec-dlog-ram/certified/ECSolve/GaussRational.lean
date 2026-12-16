import ECSolve.GaussProgram

/-!
# Arbitrary rational quadratic phases

The input numerator need not be an integral polynomial. Clearing a
common positive denominator handles all rational coefficients. In
particular, this includes integer-valued terms such as z(z−1)/2 even
when the positive modulus is even.
-/

namespace ECSolve.Gauss
open ECSolve.Scalar

structure RationalPhase (d : ℕ) where
  lo : Fin d → ℤ
  len : Fin d → ℕ
  m : ℕ
  Q : Fin d → Fin d → ℚ
  L : Fin d → ℚ
  c : ℚ

namespace RationalPhase

variable {d : ℕ} (S : RationalPhase d)

def eval (z : Fin d → ℤ) : ℚ :=
  S.c + (∑ i, S.L i*z i) + ∑ i, ∑ j, S.Q i j*z i*z j

noncomputable def total : ℂ :=
  ∑ z ∈ Fintype.piFinset (fun i => Finset.Ico (S.lo i) (S.lo i + S.len i)),
    Complex.exp (2*(Real.pi:ℂ)*Complex.I*(S.eval z:ℂ)/S.m)

def common : ℕ :=
  S.c.den * (∏ i, (S.L i).den) * (∏ i, ∏ j, (S.Q i j).den)

def clear (D : ℕ) (q : ℚ) : ℤ :=
  q.num * ((D/q.den:ℕ):ℤ)

def integral : Phase d :=
  let D := S.common
  ⟨S.lo,S.len,D*S.m,fun i j => clear D (S.Q i j),
    fun i => clear D (S.L i),clear D S.c⟩

theorem common_pos : 0 < S.common :=
  Nat.mul_pos (Nat.mul_pos S.c.den_pos (Finset.prod_pos fun _ _ => Rat.den_pos _))
    (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _)

theorem int_pos (h : 0 < S.m) : 0 < S.integral.m := Nat.mul_pos S.common_pos h

theorem clear_eq {D : ℕ} {q : ℚ} (hd : q.den ∣ D) :
    (clear D q:ℚ) = (D:ℚ)*q := by
  have he : ((D/q.den:ℕ):ℚ)*q.den = D := by exact_mod_cast Nat.div_mul_cancel hd
  rw [clear,Int.cast_mul,Int.cast_natCast,← Rat.den_mul_eq_num,← he]
  ring

theorem eval_eq (z : Fin d → ℤ) : (S.integral.eval z:ℚ) = S.common * S.eval z := by
  have hc : S.c.den ∣ S.common :=
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hl (i : Fin d) : (S.L i).den ∣ S.common :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun i => (S.L i).den) (Finset.mem_univ i)) _) _
  have hQ (i j : Fin d) : (S.Q i j).den ∣ S.common :=
    dvd_mul_of_dvd_right
      ((Finset.dvd_prod_of_mem (fun j => (S.Q i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (S.Q i j).den) (Finset.mem_univ i))) _
  simp only [Phase.eval,integral,eval,Int.cast_add,Int.cast_sum,Int.cast_mul,
    clear_eq hc,clear_eq (hl _),clear_eq (hQ _ _),mul_add,Finset.mul_sum,mul_assoc]

theorem total_eq : S.integral.total = S.total := by
  refine Finset.sum_congr rfl fun z _ => congrArg Complex.exp ?_
  have he : (S.integral.eval z:ℂ) = (S.common:ℂ) * (S.eval z:ℂ) := by
    rw [← Rat.cast_intCast,S.eval_eq,Rat.cast_mul,Rat.cast_natCast]
  rw [he,show S.integral.m = S.common*S.m from rfl,Nat.cast_mul,
    mul_left_comm (2*(Real.pi:ℂ)*Complex.I),mul_div_mul_left _ _ (by exact_mod_cast S.common_pos.ne')]

def solve (b : ℕ) : ℤ × ℤ := Gauss.solve S.integral b

theorem error (b : ℕ) (hm : 0 < S.m) :
    ‖dyadic (b+2) (S.solve b) - S.total‖ ≤ 1 / 2^b := by
  rw [← S.total_eq]
  exact Gauss.error S.integral b (S.int_pos hm)

end RationalPhase

namespace Program
open ECSolve.TraceCRT ECSolve.TraceCRT.BinaryPT
open ECSolve.Integral.Program (fin_vec fin_entry fin_entries fin_matrix_entries)

variable {I : Type} {X : I → Tree} {d : I → ℕ} {S : ∀ i, RationalPhase (d i)}

structure RationalInput (X : I → Tree) {d : I → ℕ} (S : ∀ i, RationalPhase (d i)) : Prop where
  dim : P X d
  small : Small X d
  m : P X (fun i => (S i).m)
  lo : PF X (fun i => (S i).lo)
  len : PF X (fun i => (S i).len)
  L : PF X (fun i => (S i).L)
  Q : PF₂ X (fun i => (S i).Q)
  c : P X (fun i => (S i).c)

theorem RationalInput.common (h : RationalInput X S) : P X (fun i => (S i).common) := by
  have hl : P X (fun i => ∏ j, ((S i).L j).den) := by
    refine nprod h.dim h.small ?_
    intro W Z τ ht j hj
    exact (h.L ht hj).qden
  have hq : P X (fun i => ∏ j, ∏ k, ((S i).Q j k).den) := by
    refine nprod h.dim h.small ?_
    intro W Z τ ht j hj
    refine nprod (h.dim.pull ht) (h.small.pull ht) ?_
    intro V Y σ he k hk
    exact (h.Q (ht.trans he) (hj.pull he) hk).qden
  exact (h.c.qden.nmul hl).nmul hq

theorem clear_program {n : I → ℕ} {a : I → ℚ} (hn : P X n) (ha : P X a) :
    P X (fun i => RationalPhase.clear (n i) (a i)) :=
  ha.qnum.imul (hn.ndiv ha.qden).intCast

theorem RationalInput.phase (h : RationalInput X S) : PPhase X (fun i => (S i).integral) where
  dim := h.dim
  dsmall := h.small
  modulus := h.common.nmul h.m
  lo := fun {_ _ _} he {_} hj => h.lo he hj
  len := fun {_ _ _} he {_} hj => h.len he hj
  linear := fun {_ _ _} he {_} hj => clear_program (h.common.pull he) (h.L he hj)
  quadratic := fun {_ _ _} he {_ _} hj hk => clear_program (h.common.pull he) (h.Q he hj hk)
  constant := clear_program h.common h.c

end Program
end ECSolve.Gauss
