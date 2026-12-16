import ECSolve.ScalarInterpolate
import ECIdentity.PowerBudget

/-! Integer-valued Newton basis for moving coefficients into the bases
before truncating series in §6.1. -/
namespace ECSolve.FineDigits.Newton
open ECIdentity Joint Scales Finset Scalar
variable {d : ℕ}
abbrev Index (d : ℕ) := Option (Fin d ⊕ Fin d × Fin d)

def coeff (v : (Fin d → ℤ) → ℤ) : Index d → ℤ
  | none => v 0
  | some (.inl i) => v (step i) - v 0
  | some (.inr (i,j)) => Scalar.Newton.second v i j

def basis (x : Fin d → ℤ) : Index d → ℤ
  | none => 1
  | some (.inl i) => x i
  | some (.inr (i,j)) =>
    if i = j then chooseTwo (x i) else if i < j then x i * x j else 0

theorem basis_poly (i : Index d) : Poly id 2 (fun x => basis x i) := by
  rcases i with _|i
  · exact Poly.const _
  rcases i with i|⟨i,j⟩
  · exact (Poly.coord i).mono (by decide)
  · simp only [basis]
    split
    · exact (Poly.coord i).choose
    split
    · exact (Poly.coord i).mul (Poly.coord j)
    · exact Poly.const _

theorem basis_bound {x : Fin d → ℤ} {L : ℕ} (h : ∀ i, (x i).natAbs ≤ L)
    (i : Index d) : (basis x i).natAbs ≤ L^2+1 := by
  rcases i with _|i
  · simp [basis]
  rcases i with i|⟨i,j⟩
  · exact (h _).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_succ _))
  · simp only [basis]
    split
    · exact (PowerBudget.choose_bound _).2.trans
        ((Nat.pow_le_pow_left (h i) 2).trans (Nat.le_succ _))
    split
    · rw [Int.natAbs_mul,sq]
      exact (Nat.mul_le_mul (h i) (h j)).trans (Nat.le_succ _)
    · simp

theorem formula {v : (Fin d → ℤ) → ℤ} (hv : Poly id 2 v) (x : Fin d → ℤ) :
    ∑ i, coeff v i * basis x i = v x := by
  obtain ⟨P,hP,he,_⟩ := hv
  let B : Domain (Fin d) d := ⟨Equiv.refl _,0,0⟩
  have eq : ∀ y, Joint.evalInt (B.point y) P = (v y:ℚ) := by
    intro y
    rw [show B.point y = id y by ext; simp [Domain.point,B]]
    exact he y
  have hi := Scalar.Newton.interpolate B x hP
  simp_rw [eq] at hi
  have h := Scalar.Newton.integer_formula v x hi
  let f (i j : Fin d) := Scalar.Newton.second v i j * basis x (some (.inr (i,j)))
  have hp (i j : Fin d) : f i j + f j i =
      Scalar.Newton.second v i j * x i * x j -
      if j = i then Scalar.Newton.second v i i * x i else 0 := by
    have hs : Scalar.Newton.second v j i = Scalar.Newton.second v i j := by
      unfold Scalar.Newton.second
      rw [add_comm (step j)]
      ring
    unfold f
    rw [hs]
    rcases lt_trichotomy i j with hl|hl|hl
    · simp [basis,hl,hl.ne,hl.ne',not_lt_of_ge hl.le]; ring
    · subst j
      simp only [basis,ite_true]
      linear_combination Scalar.Newton.second v i i * twice_chooseTwo (x i)
    · simp [basis,hl,hl.ne,hl.ne',not_lt_of_ge hl.le]; ring
  have ht := congrArg (fun g : Fin d → Fin d → ℤ => ∑ i, ∑ j, g i j)
    (funext fun i => funext (hp i))
  simp only [sum_add_distrib,sum_sub_distrib,Fintype.sum_ite_eq'] at ht
  rw [sum_comm (f := fun i j => f j i)] at ht
  simp only [Scalar.Newton.first,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum] at h
  rw [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type]
  change v 0 * 1 + ((∑ i, (v (step i)-v 0)*x i) + ∑ i, ∑ j, f i j) = v x
  simp only [mul_assoc] at ht
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  linarith

end ECSolve.FineDigits.Newton
