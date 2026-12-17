import ECSolve.ExpandProgram

/-!
# Explicit uniform bounds for the reconstruction work

These estimates concern the finite field and list operation counter.
The initial row cost and the scalar query cost are separate parameters.
The binary program theorem in ExpandPProgram uses the actual callbacks
instead of these operation counts.
-/

namespace ECSolve.SizeRate

open ECSolve.Expand

/-- A common scale combining the degree of the input vectors and the
jet precision. -/
def extent (B d K : ℕ) := 1 + B*edgeH B d + K

theorem shift_le (B d K : ℕ) : edgeShift B d K ≤ 25*d*(extent B d K)^2 := by
  have h : B*edgeH B d ≤ extent B d K := by unfold extent; omega
  unfold edgeShift shiftSize edgeExternal
  rw [mul_assoc (20*d), ← mul_pow]
  change (4*d+d)*(extent B d K)^2 + _ ≤ _
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)) _).trans_eq
    (by ring)

theorem tags_le (d : ℕ) : edgeTags d ≤ 30*(d+1)^2 := by
  have h := Nat.sub_le (3*d) 1
  calc
    _ ≤ 3 + 3*(3*d) + 2*(3*d)^2 := by unfold edgeTags; gcongr
    _ ≤ _ := by nlinarith

theorem slots_le (d : ℕ) : edgeSlots d ≤ 61*(d+1)^2 := by
  unfold edgeSlots
  linarith only [tags_le d, show 1 ≤ (d+1)^2 from Nat.one_le_pow _ _ (Nat.succ_pos _)]

theorem degree_le (B d K : ℕ) : edgeDegree B d K ≤ 2300*(d+1)^3*(extent B d K)^2 := by
  have ht : 2+3*edgeTags d ≤ 92*(d+1)^2 := by linarith only [tags_le d, show 1 ≤ (d+1)^2 from Nat.one_le_pow _ _ (Nat.succ_pos _)]
  unfold edgeDegree degreeLimit
  calc
    _ ≤ (92*(d+1)^2) * (25*(d+1)*(extent B d K)^2) := by
      apply Nat.mul_le_mul ht
      exact (shift_le B d K).trans (by gcongr; omega)
    _ = _ := by ring

theorem scan_le (B d K : ℕ) :
    edgeScan B d K ≤ 2362 * ((d+1) * extent B d K)^3 := by
  let m := extent B d K
  have hk : K+1 ≤ m := by unfold m extent; omega
  have hm : 1 ≤ m := by omega
  have h₁ : (K+1)*edgeDegree B d K ≤ 2300*((d+1)*m)^3 :=
    (Nat.mul_le_mul hk (degree_le B d K)).trans_eq (by unfold m; ring)
  have h₂ : (K+1)*edgeSlots d ≤ 61*((d+1)*m)^3 := by
    have ha : (d+1)^2 ≤ (d+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have hb : m ≤ m^3 := by simpa using (Nat.pow_le_pow_right hm (by decide : 1 ≤ 3))
    exact (Nat.mul_le_mul (hk.trans hb) ((slots_le d).trans (Nat.mul_le_mul_left 61 ha))).trans_eq
      (by ring)
  have h₃ : 1 ≤ ((d+1)*m)^3 := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) hm)
  change (K+1)*edgeDegree B d K + 1 + (K+1)*edgeSlots d ≤ 2362*((d+1)*m)^3
  omega

theorem scan_contains_seeds (B d K : ℕ) : 2*(3*d-1)+4 ≤ edgeScan B d K := by
  have h := Nat.le_mul_of_pos_left (edgeSlots d) (by omega : 0 < K+1)
  unfold edgeScan scanCount edgeSlots edgeTags at *
  omega

theorem work_le (K D S Q A C : ℕ) (hs : 1 ≤ S) :
    Dense.work K D (scanCount K D S) S Q A C ≤
      176*(scanCount K D S + 1)^3*(Q+1)*(A+C+1) := by
  let n := nodeCount K D
  let p := scanCount K D S
  let v := S*(7*(K+2)+8)
  let u := p+1
  let z := (Q+1)*(A+C+1)
  have hp : p ≤ u := Nat.le_succ _
  have hu : 1 ≤ u := Nat.succ_pos _
  have hz : 1 ≤ z := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hn : n ≤ p := Nat.le_add_right _ _
  have hS : S ≤ u := ((Nat.le_mul_of_pos_left _ (Nat.succ_pos K)).trans
    (Nat.le_add_left _ n)).trans hp
  have hK : K+2 ≤ u :=
    Nat.succ_le_succ ((Nat.le_mul_of_pos_right _ hs).trans (Nat.le_add_left _ n))
  have hv : v ≤ 15*u^2 := by
    refine (Nat.mul_le_mul hS (show 7*(K+2)+8 ≤ 15*u by omega)).trans_eq ?_
    ring
  have hq : Q*(C+6) ≤ 6*z := by
    refine (Nat.mul_le_mul (show Q ≤ Q+1 by omega) (show C+6 ≤ 6*(A+C+1) by omega)).trans_eq ?_
    unfold z
    ring
  have ha : A+6 ≤ 7*z := by
    have h : A+C+1 ≤ z := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    omega
  have hu₂ : 1 ≤ u^2 := Nat.one_le_pow _ _ hu
  let r := u^2*z
  have hr₁ : u^2 ≤ r := Nat.le_mul_of_pos_right _ hz
  have hr₂ : z ≤ r := Nat.le_mul_of_pos_left _ hu₂
  have hn₂ : (n+1)^2 ≤ r := (Nat.pow_le_pow_left (Nat.succ_le_succ hn) 2).trans hr₁
  have hr : 1 ≤ r := hz.trans hr₂
  have h₁ : S*(A+6) ≤ 7*(u*r) :=
    (Nat.mul_le_mul hS (ha.trans (Nat.mul_le_mul_left _ hr₂))).trans_eq (by ring)
  have h₂ : p*(10+v) ≤ 25*(u*r) :=
    (Nat.mul_le_mul hp (show 10+v ≤ 25*r by omega)).trans_eq (by ring)
  have h₃ : n*((9+v+Q*(C+6))+75*(n+1)^2) ≤ 105*(u*r) :=
    (Nat.mul_le_mul (hn.trans hp)
      (show (9+v+Q*(C+6))+75*(n+1)^2 ≤ 105*r by omega)).trans_eq (by ring)
  have hur : u ≤ u*r := Nat.le_mul_of_pos_right _ hr
  change (2 + S*(A+6)) + (p*(10+v) + 5*n + 9) +
    (n*((9+v+Q*(C+6)) + 75*(n+1)^2) + 5*(K+1) + 10) + 8 ≤
    176*u^3*(Q+1)*(A+C+1)
  rw [show 176*u^3*(Q+1)*(A+C+1) = 176*(u*r) by unfold r z; ring]
  omega

theorem prefixWork_le (B d K A C : ℕ) :
    prefixWork B d K A C ≤
      176*(edgeScan B d K+1)^3*(2*d^2*4^d+1)*(A+C+1) :=
  work_le K _ _ _ _ _ (by unfold edgeSlots; omega)

end ECSolve.SizeRate
