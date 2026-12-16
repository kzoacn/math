import ECSolve.PaperSphereCalls
import ECSolve.PaperSphereParameters
namespace ECSolve.FineDigits.SphereGrid
open PaperRate TraceCRT.BinaryPT

theorem log_sq (L : ℕ) : (Nat.clog 2 L)^2 ≤ 4*L := by
  have aux (k : ℕ) : (k+1)^2 ≤ 4*2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ 2 k]
      by_cases h : k = 0
      · subst k; decide
      by_cases hk : k = 1
      · subst k; decide
      nlinarith [show 2 ≤ k by omega]
  by_cases h : 1 < L
  · have hl := Nat.clog_pos (by decide : 1 < 2) h
    have ha := (aux (Nat.clog 2 L).pred).trans
      (Nat.mul_le_mul_left 4 (Nat.pow_pred_clog_lt_self 2 h).le)
    rwa [show (Nat.clog 2 L).pred + 1 = Nat.clog 2 L from Nat.succ_pred_eq_of_pos hl] at ha
  · interval_cases L <;> decide

theorem dim_sq {n : ℕ} (_hn : 1 < n) : (dimension n)^2 * Nat.clog 2 n ≤ 52*n := by
  let L := Nat.clog 2 n
  have hl : L ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hq : ceilQuot (12*n) L * L ≤ 13*n := by
    have := Nat.div_mul_le_self (12*n+L-1) L
    unfold ceilQuot
    omega
  let x := ceilQuot (12*n) L
  have hs : ceilSqrt x ^ 2 ≤ 4*x := by
    by_cases h : ceilSqrt x ≤ 1
    · by_cases hx : x = 0
      · have hu : ceilSqrt x ≤ 0 := ceilSqrt_le_iff.mpr (by simp [hx])
        simp [Nat.eq_zero_of_le_zero hu]
      nlinarith [show 1 ≤ x by omega]
    have hu : ¬ ceilSqrt x ≤ ceilSqrt x - 1 := by omega
    rw [ceilSqrt_le_iff] at hu
    have ht : ceilSqrt x ≤ 2*(ceilSqrt x - 1) := by omega
    nlinarith [Nat.pow_le_pow_left ht 2]
  unfold dimension SizeRate.tunedDim
  rw [one_mul]
  exact (Nat.mul_le_mul_right L hs).trans (by unfold x; rw [mul_assoc]; omega)

theorem dim_log {n : ℕ} (hn : 1 < n) :
    dimension n * Nat.clog 2 (Nat.clog 2 n) ≤ 15 * ceilSqrt n := by
  have h := Nat.mul_le_mul_left (dimension n ^ 2) (log_sq (Nat.clog 2 n))
  nlinarith [dim_sq hn,le_ceilSqrt_sq n]

theorem log_head {n e s : ℕ} (he : e+1 ≤ Nat.clog 2 n ^ s) :
    Nat.clog 2 (e+1) ≤ Nat.clog 2 (Nat.clog 2 n)*s := by
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact he.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

theorem rank_le {a m g d n s e : ℕ} (hn : 1 < n)
    (hd : d ≤ dimension n) (he : e+1 ≤ Nat.clog 2 n ^ s)
    (ha : a ≤ 5*ceilSqrt n) (hm : m ≤ 7*dimension n)
    (hg : dimension n * g ≤ 5*ceilSqrt n) :
    rank a m (2*g) (d+1) e ≤ (189+240*s)*ceilSqrt n := by
  have hp := SizeRate.tunedDim_pos (by decide : 0 < 12) (by decide : 0 < 1) hn
  have hd' : d+1 ≤ 2*dimension n := by change 0 < dimension n at hp; omega
  rw [rank_eq]
  have h1 := Nat.mul_le_mul_left (4*g+1) hm
  have h2 := Nat.mul_le_mul hd' (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (log_head he)) 2)
  nlinarith only [ha,h1,h2,hg,dim_bound n,Nat.mul_le_mul_right s (dim_log hn)]


theorem clog_dim {n : ℕ} (hn : 1 < n) : Nat.clog 2 n ≤ 2*dimension n := by
  have aux (k : ℕ) : (k+1)^3 ≤ 16*2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ 2 k]
      by_cases hk : k ≤ 3
      · interval_cases k <;> decide
      have hx : 4*(k+1+1) ≤ 5*(k+1) := by omega
      nlinarith only [Nat.pow_le_pow_left hx 3,ih,Nat.zero_le (2^k)]
  let L := Nat.clog 2 n
  have hl : 0 < L := Nat.clog_pos (by decide) hn
  have ht := (aux L.pred).trans (Nat.mul_le_mul_left 16 (Nat.pow_pred_clog_lt_self 2 hn).le)
  rw [show L.pred + 1 = L from Nat.succ_pred_eq_of_pos hl] at ht
  have hx : 12*n ≤ dimension n ^ 2 * L := by
    unfold dimension SizeRate.tunedDim
    rw [one_mul]
    refine le_trans ?_ (Nat.mul_le_mul_right L (le_ceilSqrt_sq _))
    have hx := Nat.mod_add_div (12*n+L-1) L
    have hu := Nat.mod_lt (12*n+L-1) hl
    change 12*n ≤ ceilQuot (12*n) L * L
    rw [mul_comm _ L,ceilQuot]
    omega
  have hy : L^2 ≤ (2*dimension n)^2 := by
    apply Nat.le_of_mul_le_mul_left _ hl
    nlinarith only [hx,ht,Nat.zero_le n]
  change L ≤ _
  nlinarith

end ECSolve.FineDigits.SphereGrid
