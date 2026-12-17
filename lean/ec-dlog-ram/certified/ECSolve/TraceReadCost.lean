import ECSolve.TraceReadProgram

/-!
# Total charge for one prime

The counter includes arithmetic on the field cells, list traversals,
loop branches and arithmetic on the loop indices and input integers.
The primitive costs are word costs. Binary implementations are treated
separately.
-/

namespace ECSolve.TraceRead

open WeierstrassCurve

variable {K : Type*} [Field K] [DecidableEq K]

/-- A polynomial in the input bit length of the field size, the prime
and the number of input coefficients. -/
def budget (q ℓ d : ℕ) :=
  (ℓ + 1) * ((18 * q.size + 2100000 * ℓ + 1050100) * (65536 * (d + 3)^3))

namespace Surface

theorem cost_check (S : Surface K) (q ℓ m : ℕ) (hl : 0 < ℓ) :
    (S.check q ℓ m).cost + 7 ≤ (18*q.size + 2100000*ℓ + 1050100) * S.fee := by
  have hs : (XY.start (S := S)).cost = 13 := XY.cost_start
  have hA := XY.cost_second (S := S) q
  have hB := XY.cost_times (XY.start (S := S)) (q % ℓ)
  have hF := XY.cost_first (S := S) q
  have hC := XY.cost_times (XY.first (S := S) q) (traceDigit q ℓ m)
  have hq := Nat.mul_le_mul_right (1048576*S.fee + 12) (Nat.mod_lt q hl).le
  have ht : traceDigit q ℓ m ≤ ℓ := (Nat.mod_lt _ hl).le
  have hm := Nat.mul_le_mul_right (1048576*S.fee + 12) ht
  have hh := Nat.mul_le_mul_left ℓ S.fee_lower
  have hp := S.fee_lower
  simp only [check]
  split
  · have hr := XY.cost_checksInverse (XY.second (S := S) q)
      ((XY.start (S := S)).times (q % ℓ)).val
    simp only
    nlinarith [Nat.zero_le (q.size*S.fee), Nat.zero_le (ℓ*S.fee)]
  · have hr := XY.cost_checksSum (XY.second (S := S) q)
      ((XY.start (S := S)).times (q % ℓ)).val
      ((XY.first (S := S) q).times (traceDigit q ℓ m)).val
    simp only
    nlinarith [Nat.zero_le (ℓ*S.fee)]

theorem cost_scan (S : Surface K) (q ℓ k : ℕ) (hk : k ≤ ℓ) :
    (S.scan q ℓ k).cost ≤ 3 + k * ((18*q.size + 2100000*ℓ + 1050100) * S.fee) := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    have h := ih (by omega)
    have ht := S.cost_check q ℓ k (by omega)
    rw [scan, Nat.succ_mul k]
    simp only
    omega

end Surface

theorem cost_readResidue (W : Affine K) (q ℓ : ℕ) (g : List K) :
    (readResidue W q ℓ g).cost ≤ budget q ℓ g.length := by
  let c := (18*q.size + 2100000*ℓ + 1050100) * (65536*(g.length+3)^3)
  have hc : 8 * g.length + 11 ≤ c := by
    have h₁ : g.length+3 ≤ (g.length+3)^3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < g.length+3)
        (show 1 ≤ 3 by decide)
    have h₂ : 65536 * (g.length+3)^3 ≤ c := Nat.le_mul_of_pos_left _ (by omega)
    omega
  change _ ≤ (ℓ+1)*c
  rw [Nat.succ_mul]
  simp only [readResidue, Dense.cost_lead]
  split
  · simp only
    omega
  next h =>
    let S : Surface K := ⟨W,g,mt (Dense.lead_none _).mpr h⟩
    have hs : (S.scan q ℓ ℓ).cost ≤ 3 + ℓ*c := S.cost_scan q ℓ ℓ le_rfl
    change 8*g.length + 2 + (S.scan q ℓ ℓ).cost + 6 ≤ _
    omega

theorem budget_mono {q ℓ d t : ℕ} (hd : d ≤ t) : budget q ℓ d ≤ budget q ℓ t := by
  unfold budget
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right hd _) _)))

theorem cost_read_of_length (W : Affine K) (q ℓ : ℕ) (g : List K) (h : g.length ≤ ℓ^2 + 1) :
    (readResidue W q ℓ g).cost ≤ budget q ℓ (ℓ^2 + 1) :=
  (cost_readResidue W q ℓ g).trans (budget_mono h)

end ECSolve.TraceRead
