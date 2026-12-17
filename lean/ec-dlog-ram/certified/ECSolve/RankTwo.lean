import ECSolve.Descent
import ECSolve.Seeds
import ECSolve.Search
import ECIdentity.Digits

/-!
# The rank-two theorem, with the net constructed from the input

The theorem uses a smooth marked curve in tangent coordinates and an odd
annihilator prime to the characteristic. It proves correctness of the
specific interval sums, including failure of membership and recovery of
the true order. It does not price the interval sums or find an annihilator.
-/

noncomputable section
namespace ECSolve.Chart.Input

open ECIdentity ECIdentity.Uniqueness ECIdentity.Search ECIdentity.Digits
  WeierstrassCurve.Affine

variable {K : Type*} [Field K] (B : Input K) {z : Fin 2 → K} (h : Seeds z 0)

def P : B.curve.Point := Point.some 0 0 (nonsingular_zero.mpr ⟨rfl,Or.inl B.ha⟩)

theorem equation : B.curve.Equation B.x B.y := by
  rw [equation_iff]
  simp only [curve,zero_mul,add_zero]
  have he := B.onCurve
  unfold cubic at he
  linear_combination he

def Q (hd : B.curve.Δ ≠ 0) : B.curve.Point :=
  Point.some B.x B.y ((equation_iff_nonsingular_of_Δ_ne_zero hd).mp B.equation)

theorem spans : (B.frame h).Spans := by
  unfold ECSolve.Frame.Spans
  apply top_unique
  rw [← axes_generate (ι := Fin 2)]
  apply AddSubgroup.closure_mono
  rintro _ ⟨i,rfl⟩
  change (B.frame h).W (axis i) ≠ 0
  fin_cases i
  · exact ne_of_eq_of_ne (B.frame h).one one_ne_zero
  exact ne_of_eq_of_ne (B.mark h).1 one_ne_zero

theorem regular (hd : B.curve.Δ ≠ 0) : (B.frame h).Regular :=
  (B.frame h).regular_of_smooth hd

variable [DecidableEq K] (hd : B.curve.Δ ≠ 0) (hp : Long B.P)

def π : (Fin 2 → ℤ) →+ B.curve.Point :=
  (B.frame h).hom (B.regular h hd) (B.spans h) hp

theorem first_eq : B.π h hd hp first = B.P :=
  (B.frame h).base_point (B.regular h hd)

theorem second_eq : B.π h hd hp second = B.Q hd := by
  let F := B.frame h
  have hv : F.W second ≠ 0 := ne_of_eq_of_ne (B.mark h).1 one_ne_zero
  change F.point (B.regular h hd) second = B.Q hd
  have hx : F.x second = B.x := by
    unfold F
    rw [ECSolve.Frame.x,(B.mark h).2.2.1,(B.mark h).1,one_pow,div_one]
  have hy : F.y second = B.y := by
    unfold F
    rw [ECSolve.Frame.y,(B.mark h).2.2.2,(B.mark h).1,one_pow,mul_one,
      mul_div_cancel_left₀ _ (B.frame h).ha]
  rw [F.point_affine _ hv,Q]
  congr 1

theorem value (v : Fin 2 → ℤ) :
    B.π h hd hp v = v 1 • B.Q hd + v 0 • B.P := by
  have he := congrArg (B.π h hd hp) (expand v)
  simpa only [map_add,map_zsmul,B.first_eq,B.second_eq] using he

include hp in
theorem zeros (v : Fin 2 → ℤ) :
    (B.frame h).W v = 0 ↔ v 1 • B.Q hd + v 0 • B.P = 0 := by
  rw [← B.value h hd hp v]
  exact (B.frame h).kernel _ _ _ v

theorem killed {m : ℕ} (hP : m • B.P = 0) (hQ : m • B.Q hd = 0) (v : Fin 2 → ℤ) :
    m • B.π h hd hp v = 0 := by
  rw [B.value,smul_add,smul_comm m (v 1),smul_comm m (v 0),hP,hQ,smul_zero,smul_zero,add_zero]

variable {b d : ℕ}

omit [DecidableEq K] in
theorem increasing (w : Word b d) (i : ℕ) (hi : i < (schedule w).length) :
    endpoint w i ≤ endpoint w (i+1) := by
  rw [endpoint_succ hi]
  exact Nat.le_add_right _ _

omit [DecidableEq K] in
theorem steps (w : Word b d) (hb : Odd b) (i : ℕ) (hi : i < (schedule w).length) :
    Odd (endpoint w (i+1) - endpoint w i) := by
  rw [endpoint_succ hi,Nat.add_sub_cancel_left,weight]
  exact (piece_bound hi).2.1.mul hb.pow

def weightAt (w : Word b d) (u : Fin 2 → ℤ) :=
  (B.frame h).scan (endpoint w) (schedule w).length u

include hp in
theorem radix (w : Word b d) (hb : Odd b) (hm : Odd (number w)) (hc : (number w : K) ≠ 0)
    (hP : number w • B.P = 0) (hQ : number w • B.Q hd = 0) :
    (∃! t, Trace (B.weightAt h w 0) (B.weightAt h w second) (number w) t) ∧
      ∀ t, Trace (B.weightAt h w 0) (B.weightAt h w second) (number w) t →
        Certified B.P (B.Q hd) (number w) t := by
  have hh : endpoint w (schedule w).length = number w := cut_end w
  have h₂ : (B.frame h).hom (B.regular h hd) (B.spans h) hp second = B.Q hd :=
    B.second_eq h hd hp
  have t := (B.frame h).search (B.regular h hd) (B.spans h) hp (a := endpoint w) (cut_zero _ _)
    (increasing w) (steps w hb) (by rw [hh];exact hm) (by rw [hh];exact hc)
    (by rw [hh];exact hP) second (by rw [hh,h₂];exact hQ)
  rw [hh,h₂] at t
  exact t

variable [Fintype K]

def chosen (hq : 9 ≤ Fintype.card K) := Classical.choose (seeds_of_card hq)

omit [DecidableEq K] in
theorem chosen_ok (hq : 9 ≤ Fintype.card K) : Seeds (chosen hq) 0 :=
  Classical.choose_spec (seeds_of_card hq)

def weights (hq : 9 ≤ Fintype.card K) (b d m : ℕ) (hm : m < b^d) :=
  B.weightAt (chosen_ok hq) (digits b d m hm)

include hp in
/-- No net, divisor identity, theta comparison, or prefix oracle correctness
axiom occurs among the hypotheses. The query bounds are part of Certified. -/
theorem odd_search (hq : 9 ≤ Fintype.card K) {m : ℕ} (hb : Odd b) (hsize : m < b^d)
    (hm : Odd m) (hc : (m:K) ≠ 0) (hP : m • B.P = 0) (hQ : m • B.Q hd = 0) :
    let wt := B.weights hq b d m hsize
    (∃! t, Trace (wt 0) (wt second) m t) ∧
      ∀ t, Trace (wt 0) (wt second) m t → Certified B.P (B.Q hd) m t := by
  let w := digits b d m hsize
  have he : number w = m := number_digits hsize
  have t := B.radix (chosen_ok hq) hd hp w hb (by rw [he];exact hm) (by rw [he];exact hc)
    (by rw [he];exact hP) (by rw [he];exact hQ)
  rw [he] at t
  exact t

end ECSolve.Chart.Input
