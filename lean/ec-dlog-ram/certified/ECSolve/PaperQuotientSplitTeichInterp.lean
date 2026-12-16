import ECSolve.PaperQuotientSplitTeich

/-! Divided differences at distinct Teichmüller lifts. A finite geometric
series supplies each inverse over the ring with nilpotents. The table of
differences is materialized once per round. -/
noncomputable section
namespace ECSolve.ShortBox.Teich
open Primary Finset Polynomial
variable (B : Presentation) (D : ℕ)

theorem down_pow_zero (x : RingAt B D) (hx : down B D x = 0) :
    x^(height B D+1) = 0 := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy : red B y = 0 := hx
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem,ideal,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  exact pow_dvd_pow_of_dvd (kernel B y hy) _

def differenceInverse (x y : B.K) :=
  let u := lift B D (x-y)⁻¹
  let z := 1 - u * (lift B D x - lift B D y)
  u * ∑ i ∈ range (height B D+1), z^i

theorem differenceInverse_mul {x y : B.K} (h : x ≠ y) :
    differenceInverse B D x y * (lift B D x - lift B D y) = 1 := by
  let u := lift B D (x-y)⁻¹
  let z := 1 - u * (lift B D x - lift B D y)
  have hz : down B D z = 0 := by
    simp [z,u,down_lift,sub_ne_zero.mpr h]
  have he := geom_sum_mul_neg z (height B D+1)
  rw [down_pow_zero B D z hz,sub_zero,
    show 1-z = u * (lift B D x - lift B D y) by unfold z; ring] at he
  unfold differenceInverse
  dsimp only
  rw [mul_comm (lift B D (x-y)⁻¹),mul_assoc]
  exact he

theorem lift_sub_unit {x y : B.K} (h : x ≠ y) :
    IsUnit (lift B D x - lift B D y) :=
  isUnit_of_mul_isUnit_right (x := differenceInverse B D x y) (by rw [differenceInverse_mul B D h]; exact isUnit_one)

def differences {n : ℕ} (nodes : Fin (n+1) → B.K) (v : Fin (n+1) → RingAt B D) :=
  Vector.ofFn fun i : Fin n => differenceInverse B D (nodes i.succ) (nodes 0) *
    (v i.succ - v 0)

def interpolateAt : {d : ℕ} → (Fin (d+1) → B.K) → (Fin (d+1) → RingAt B D) →
    Polynomial (RingAt B D)
  | 0,_,v => C (v 0)
  | _+1,nodes,v =>
    let u := differences B D nodes v
    C (v 0) + (X - C (lift B D (nodes 0))) *
      interpolateAt (fun i => nodes i.succ) (fun i => u[i.val])

theorem interpolateAt_eq {d : ℕ} (nodes : Fin (d+1) → B.K) (hinj : Function.Injective nodes)
    (P : Polynomial (RingAt B D)) (hdeg : P.natDegree ≤ d)
    (values : Fin (d+1) → RingAt B D)
    (hvals : ∀ i, values i = P.eval (lift B D (nodes i))) :
    interpolateAt B D nodes values = P := by
  let : Nontrivial (RingAt B D) := (down B D).domain_nontrivial
  induction d generalizing P with
  | zero =>
    rw [interpolateAt,hvals]
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    conv_lhs => rw [he,eval_C]
    exact he.symm
  | succ d ih =>
    let a := lift B D (nodes 0)
    let Q := P /ₘ (X-C a)
    have he : C (P.eval a) + (X-C a) * Q = P := by
      rw [← modByMonic_X_sub_C_eq_C_eval]
      exact modByMonic_add_div _ _
    have hd : Q.natDegree ≤ d := by
      rw [show Q = P /ₘ (X-C a) by rfl,natDegree_divByMonic _ (monic_X_sub_C _),
        natDegree_X_sub_C]
      omega
    rw [interpolateAt]
    dsimp only
    rw [ih (fun i => nodes i.succ) (hinj.comp (Fin.succ_injective _)) Q hd _ ?_,hvals 0]
    · exact he
    intro i
    have hn : nodes i.succ ≠ nodes 0 := fun h => Fin.succ_ne_zero i (hinj h)
    have hh := congrArg (Polynomial.eval (lift B D (nodes i.succ))) he
    simp only [eval_add,eval_C,eval_mul,eval_sub,eval_X] at hh
    simp only [differences,Vector.getElem_ofFn,hvals]
    rw [← hh,add_sub_cancel_left,← mul_assoc]
    rw [show a = lift B D (nodes 0) by rfl,differenceInverse_mul B D hn,one_mul]

end ECSolve.ShortBox.Teich
