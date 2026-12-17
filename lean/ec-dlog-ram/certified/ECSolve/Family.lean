import ECSolve.FamilyFrame

/-!
# Quadratic relations for simultaneous marked deformations

The same polynomial coefficients specialize to the prescribed destination
and lift on all formal branches. The anchor uses the auxiliary equation
with roots zero and one, so the branch index can run over every column.
-/

noncomputable section
namespace ECSolve.Family

open Chart Polynomial

variable {ι K : Type*} [Field K]

/-- The polynomial representative of a line. -/
def lin (a b : K) : K[X] := C a + X * C (b-a)

theorem lin_end (a b : K) : (lin a b).eval 1 = b := by simp [lin]

theorem lin_series (a b : K) : (lin a b : PowerSeries K) = line a b := by
  rw [lin,coe_add,coe_mul,coe_X,coe_C,coe_C,line]

theorem lin_degree (a b : K) : (lin a b).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · rw [natDegree_C]; exact Nat.zero_le _
  exact natDegree_mul_le.trans (by rw [natDegree_X,natDegree_C])

namespace Data

variable [LinearOrder ι] (D : Data ι K)

def L (i : ι) : K[X] :=
  if i = D.o then -1 else
    lin (r₀ (D.z D.o)) D.F.r * lin (D.x₀ i) (D.x i) + lin (a₀ (D.z D.o)) D.F.a

def N (i : ι) : K[X] :=
  if i = D.o then 0 else
    lin (D.x₀ i) (D.x i)^3 + lin (s₀ (D.z D.o)) D.F.s * lin (D.x₀ i) (D.x i)^2

theorem L_degree (i : ι) : (D.L i).natDegree ≤ 2 := by
  unfold L
  split
  · simp
  apply natDegree_add_le_of_degree_le
  · exact natDegree_mul_le.trans (Nat.add_le_add (lin_degree _ _) (lin_degree _ _))
  exact (lin_degree _ _).trans (by decide)

theorem N_degree (i : ι) : (D.N i).natDegree ≤ 3 := by
  unfold N
  split
  · simp
  apply natDegree_add_le_of_degree_le
  · exact natDegree_pow_le.trans (Nat.mul_le_mul_left 3 (lin_degree _ _))
  exact natDegree_mul_le.trans (Nat.add_le_add (lin_degree _ _)
    (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (lin_degree _ _))))

theorem endpoint (i : ι) :
    D.y₀ i ^ 2 + (D.L i).eval 1 * D.y₀ i = (D.N i).eval 1 := by
  by_cases hi : i = D.o
  · simp [y₀,N,hi]
  simp only [y₀,L,N,if_neg hi,eval_add,eval_mul,eval_pow,lin_end]
  exact sub_eq_zero.mp (D.mark hi).equation

variable [Fintype ι]

theorem branch_equation (i : ι) (b : Bool) :
    D.Y i b ^ 2 + (D.L i : PowerSeries K) * D.Y i b = (D.N i : PowerSeries K) := by
  by_cases hi : i = D.o
  · cases b <;> simp [L,N,Y,hi]
  simp only [L,N,if_neg hi,coe_add,coe_mul,coe_pow,lin_series]
  exact sub_eq_zero.mp (D.Y_equation hi b)

theorem valid : Project.Valid D.y₀ D.Y D.L D.N where
  unit := D.unit_Y
  degL := D.L_degree
  degN i := (D.N_degree i).trans (by decide)
  base := D.endpoint
  branch := D.branch_equation

end Data
end ECSolve.Family
