import ECSolve.Bounds

/-!
# Quartic precision in the radix

An ordinary entry has radius proportional to B². A quotient uses
three entries of radius proportional to B, and has homogeneous degree
at most B². The two kinds of slots thus fit the same power of a fixed
short-index denominator.
-/

namespace ECSolve.TightDegree

def coefficient (d : ℕ) := 100*(d+1)^3+1

def base (d : ℕ) := 2*Height.cap (4*(3*d-1)+6)*(13*3^(3*d-1-1))

def slotPower (B d : ℕ) := 8*(coefficient d)^2*B^4

def order (B d : ℕ) := (base d+1)*(5*d*slotPower B d)

def precision (B d : ℕ) := 2*order B d

def poolSize (B d : ℕ) := max (Expand.edgeScan B d (precision B d)) (2*(3*d-1)+4)

theorem sufficient_scan (B d : ℕ) : Expand.edgeScan B d (precision B d) ≤ poolSize B d :=
  le_max_left _ _

theorem sufficient_seeds (B d : ℕ) : 2*(3*d-1)+4 ≤ poolSize B d :=
  le_max_right _ _

theorem precision_quartic (B d : ℕ) : precision B d = precision 1 d * B^4 := by
  unfold precision order slotPower
  rw [one_pow, mul_one]
  simp only [mul_assoc]

theorem base_pos (d : ℕ) : 0 < base d := by
  unfold base Height.cap
  positivity

theorem ordinary_power (B d : ℕ) : 8*(coefficient d * B^2)^2 = slotPower B d := by
  unfold slotPower
  ring

theorem quotient_power (B d : ℕ) : 8*(coefficient d * B)^2 * B^2 = slotPower B d := by
  unfold slotPower
  ring

private theorem compare {B a c : ℕ} (hB : 3 ≤ B) (ha : 1 ≤ a) (hc : 10 ≤ c) (d : ℕ) :
    (a+1)*(5*d*(8*(c+1)^2*B^4)) ≤ (a*(8*(c*B^2+1)^2)+1)*(4*d+d*B^2) := by
  have ht : 10*((c+1)*B^2) ≤ 11*(c*B^2+1) := by
    have := Nat.mul_le_mul_right (B^2) hc
    rw [add_mul, one_mul]
    omega
  have hs := Nat.pow_le_pow_left ht 2
  rw [mul_pow, mul_pow 11] at hs
  have hq : 10*((c+1)*B^2)^2 ≤ 13*(c*B^2+1)^2 := by omega
  calc
    _ ≤ (2*a)*(5*d*(8*(c+1)^2*B^4)) := Nat.mul_le_mul_right _ (by omega)
    _ = (a*8*d) * (10*((c+1)*B^2)^2) := by ring
    _ ≤ (a*8*d) * (13*(c*B^2+1)^2) := Nat.mul_le_mul_left _ hq
    _ = (a*(8*(c*B^2+1)^2))*(4*d+d*9) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB 2)) _)

theorem order_le {B : ℕ} (hB : 3 ≤ B) (d : ℕ) :
    order B d ≤ Degree.order B d (Degree.netBudget B d) := by
  have hc : 10 ≤ 100*(d+1)^3 :=
    le_trans (by decide : 10 ≤ 100) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  exact compare hB (base_pos d) hc d

theorem precision_le {B : ℕ} (hB : 3 ≤ B) (d : ℕ) :
    precision B d ≤ Bounds.precision B d :=
  Nat.mul_le_mul_left 2 (order_le hB d)

theorem poolSize_le {B : ℕ} (hB : 3 ≤ B) (d : ℕ) :
    poolSize B d ≤ Bounds.poolSize B d := by
  have h := precision_le hB d
  unfold poolSize Bounds.poolSize Expand.edgeScan Expand.scanCount Expand.nodeCount
    Expand.edgeDegree Expand.degreeLimit Expand.edgeShift Expand.shiftSize
  gcongr

end ECSolve.TightDegree
