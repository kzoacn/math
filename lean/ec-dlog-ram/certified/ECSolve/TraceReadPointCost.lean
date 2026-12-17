import ECSolve.TraceReadPoint

/-!
# Fixed bounds for the point formulas

Bounds below count the elementary cell charges of the actual fraction
formulas. They are deliberately loose and allow computing a fixed
subexpression separately at each occurrence.
-/

namespace ECSolve.TraceRead

variable {K : Type*} [Field K] {S : Surface K}

namespace Ratio

def Fits (r : Ratio S) (u : ℕ) : Prop := r.cost ≤ u * S.fee

variable {r t : Ratio S} {u v : ℕ}

theorem Fits.mono (h : Fits r u) (hu : u ≤ v) : Fits r v :=
  Nat.le_trans h (Nat.mul_le_mul_right _ hu)

theorem fits_load (r : Ratio S) : Fits r.load 1 := by
  change 2 ≤ 1 * S.fee
  rw [one_mul]
  exact (show 2 ≤ 65536 by decide).trans S.fee_lower

theorem fits_co (S : Surface K) (a : K) : Fits (S := S) (co a) 1 := by
  change 6 ≤ 1 * S.fee
  rw [one_mul]
  exact (show 6 ≤ 65536 by decide).trans S.fee_lower

variable [DecidableEq K]

theorem Fits.add (h : Fits r u) (k : Fits t v) : Fits (r+t) (2*u+2*v+4) := by
  unfold Fits at *
  rw [add_mul,add_mul,mul_assoc,mul_assoc]
  have := cost_add r t
  omega

theorem Fits.sub (h : Fits r u) (k : Fits t v) : Fits (r-t) (2*u+2*v+4) := by
  unfold Fits at *
  rw [add_mul,add_mul,mul_assoc,mul_assoc]
  have := cost_sub r t
  omega

theorem Fits.mul (h : Fits r u) (k : Fits t v) : Fits (r*t) (u+v+2) := by
  unfold Fits at *
  rw [add_mul,add_mul]
  have := cost_mul r t
  omega

theorem Fits.div (h : Fits r u) (k : Fits t v) : Fits (r/t) (u+v+2) := by
  unfold Fits at *
  rw [add_mul,add_mul]
  have := cost_div r t
  omega

end Ratio

namespace XY

open Ratio

theorem cost_load (A : XY S) : A.load.cost = 4 := rfl

theorem cost_start : (start : XY S).cost = 13 := rfl

variable [DecidableEq K]

theorem cost_first (q : ℕ) :
    (first q : XY S).cost ≤ (6*q.size + 3) * S.fee := by
  have hx := Cell.cost_power (Cell.varX (S := S)) q
  have hy := Cell.cost_power (Cell.varY (S := S)) q
  have hl := S.fee_lower
  change (Cell.varX (S := S) |>.power q).cost + 3 +
    ((Cell.varY (S := S) |>.power q).cost + 3) ≤ _
  rw [show (Cell.varX (S := S)).cost = 4 from rfl] at hx
  rw [show (Cell.varY (S := S)).cost = 3 from rfl] at hy
  nlinarith

theorem cost_second (q : ℕ) :
    (second q : XY S).cost ≤ (12*q.size + 5) * S.fee := by
  have hx := Cell.cost_power (Cell.varX (S := S)) q
  have hy := Cell.cost_power (Cell.varY (S := S)) q
  have hu := Cell.cost_power ((Cell.varX (S := S)).power q) q
  have hv := Cell.cost_power ((Cell.varY (S := S)).power q) q
  have hl := S.fee_lower
  change (((Cell.varX (S := S)).power q).power q).cost + 3 +
    ((((Cell.varY (S := S)).power q).power q).cost + 3) ≤ _
  rw [show (Cell.varX (S := S)).cost = 4 from rfl] at hx
  rw [show (Cell.varY (S := S)).cost = 3 from rfl] at hy
  nlinarith

theorem fits_negY {x y : Ratio S} {u v : ℕ} (hx : Fits x u) (hy : Fits y v) :
    Fits (negY x y) (2*(2*(2*1+2*v+4)+2*(1+u+2)+4)+2*1+4) := by
  unfold negY
  have h₁ := (fits_co S 0).sub hy
  have h₂ := (fits_co S S.W.a₁).mul hx
  have h₃ := h₁.sub h₂
  have h₄ := h₃.sub (fits_co S S.W.a₃)
  exact h₄

theorem cost_neg_load (A : XY S) : A.load.neg.cost ≤ 64*S.fee := by
  have hx : A.load.x.cost ≤ 1 * S.fee := fits_load A.x
  have hh := fits_negY (fits_load A.x) (fits_load A.y)
  have hy : (negY A.x.load A.y.load).cost ≤ 62 * S.fee := hh
  change A.load.x.cost + (negY A.x.load A.y.load).cost ≤ _
  omega

theorem fits_secant (A B : XY S) : Fits (A.load.secant B.load) 284 :=
  (((fits_load A.y).sub (fits_load B.y)).div ((fits_load A.x).sub (fits_load B.x))).mono
    (by decide)

theorem fits_tangent (A : XY S) : Fits A.load.tangent 284 := by
  have hx := fits_load A.x
  have hy := fits_load A.y
  have h₁ := (fits_co S 3).mul (hx.mul hx)
  have h₂ := ((fits_co S 2).mul (fits_co S S.W.a₂)).mul hx
  have hu := ((h₁.add h₂).add (fits_co S S.W.a₄)).sub ((fits_co S S.W.a₁).mul hy)
  have hv := hu.div (hy.sub (fits_negY hx hy))
  unfold tangent load
  exact hv

theorem cost_line_load (A B : XY S) {m : Ratio S} (hm : Fits m 284) :
    (line A.load B.load m).cost ≤ 1048576 * S.fee := by
  have hx : Fits (lineX A.load B.load m) 13786 := by
    unfold lineX load
    have h₁ := (hm.mul hm).add ((fits_co S S.W.a₁).mul hm)
    have h₂ := (h₁.sub (fits_co S S.W.a₂)).sub (fits_load A.x)
    have h₃ := h₂.sub (fits_load B.x)
    exact h₃
  have hy := fits_negY hx ((hm.mul (hx.sub (fits_load A.x))).add (fits_load A.y))
  have ht : (line A.load B.load m).y.cost ≤ 1000000 * S.fee := by
    unfold line
    exact hy.mono (by decide)
  have hs : (line A.load B.load m).x.cost ≤ 13786 * S.fee := by
    unfold line
    exact hx
  unfold cost
  omega

theorem cost_chord_load (A B : XY S) :
    (A.load.chord B.load).cost ≤ 1048576 * S.fee := cost_line_load _ _ (fits_secant A B)

theorem cost_double_load (A : XY S) :
    A.load.double.cost ≤ 1048576 * S.fee := cost_line_load _ _ (fits_tangent A)

theorem cost_same (A B : XY S) : (same A B).cost ≤ A.cost + B.cost + 9*S.fee := by
  have hx := Ratio.cost_same A.x B.x
  have hy := Ratio.cost_same A.y B.y
  have hl := S.fee_lower
  simp only [same, cost]
  omega

end XY
end ECSolve.TraceRead
