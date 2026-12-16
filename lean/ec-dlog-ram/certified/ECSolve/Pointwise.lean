import ECSolve.Evaluate

/-!
# The individual weights as finite field computations

This provides a reference implementation for the weights fed to interval
sums. The fast simultaneous summation problem is separate.
-/

namespace ECSolve.Chart.Input
open ECIdentity ECIdentity.Digits ECIdentity.Telescope ECIdentity.Search Finset

variable {K : Type*} [Field K] (B : Input K)
    {z : Fin 2 → K} (h : Seeds z 0) {b d : ℕ}

def evalW (v : Fin 2 → ℤ) := B.evaluate (v 1) (v 0)

theorem evalW_eq : B.evalW = (B.frame h).W := funext (B.evaluate_vector h)

variable [DecidableEq K]

def evalC (j : ℕ) (v : Fin 2 → ℤ) :=
  let f := B.evalW v
  if f = 0 then (j:K) * (-(B.evalW (v+first) * B.evalW (v-first)))^((j^2-1)/2)
  else B.evalW (j • v) / f

def direct (w : Word b d) (u : Fin 2 → ℤ) (i : ℕ) :=
  let v := i • first-u
  weighted B.evalW first v (endpoint w) (fun k => B.evalC k v) (schedule w).length

variable (hd : B.curve.Δ ≠ 0) (hp : Long B.P)

theorem evalC_eq {v : Fin 2 → ℤ} {m : ℕ} (hm : Odd m) (hk : m • B.π h hd hp v = 0)
    {j : ℕ} (hj : Odd j) : B.evalC j v = (B.frame h).C j v := by
  let F := B.frame h
  have hz : F.W (m • v) = 0 := by
    rw [F.kernel (B.regular h hd) (B.spans h) hp,map_nsmul]
    exact hk
  unfold evalC
  rw [B.evalW_eq h]
  dsimp only
  split
  next hv => exact (F.C_zero hv hj).symm
  next hv =>
    have t := F.mul_odd (B.regular h hd) (B.spans h) hp
      (F.no_double_zero (B.regular h hd) (B.spans h) hp hm hz) hj
    exact (div_eq_iff hv).mpr (t.trans (mul_comm _ _))

include hp in
theorem direct_eq (w : Word b d) (hb : Odd b) (hm : Odd (number w))
    (hP : number w • B.P = 0) (hQ : number w • B.Q hd = 0)
    (u : Fin 2 → ℤ) : B.direct w u = B.weightAt h w u := by
  funext i
  unfold direct weightAt ECSolve.Frame.scan ECSolve.Frame.mass weighted
  rw [B.evalW_eq h,B.first_axis]
  refine sum_congr rfl (fun k hk => ?_)
  have he := B.evalC_eq h hd hp hm (B.killed h hd hp hP hQ (i • first-u))
    (steps w hb k (mem_range.mp hk))
  dsimp only
  rw [he]

include hp in
theorem direct_search [Fintype K] (hq : 9 ≤ Fintype.card K) {m : ℕ} (hb : Odd b)
    (hsize : m < b^d) (hm : Odd m) (hc : (m:K) ≠ 0)
    (hP : m • B.P = 0) (hQ : m • B.Q hd = 0) :
    let wt := B.direct (digits b d m hsize)
    (∃! t, Trace (wt 0) (wt second) m t) ∧
      ∀ t, Trace (wt 0) (wt second) m t → Certified B.P (B.Q hd) m t := by
  let w := digits b d m hsize
  have he : number w = m := number_digits hsize
  have hh := B.direct_eq (chosen_ok hq) hd hp w hb (by rw [he];exact hm)
    (by rw [he];exact hP) (by rw [he];exact hQ)
  change (∃! t, Trace (B.direct w 0) (B.direct w second) m t) ∧
    ∀ t, Trace (B.direct w 0) (B.direct w second) m t → Certified B.P (B.Q hd) m t
  rw [hh,hh]
  exact B.odd_search hd hp hq hb hsize hm hc hP hQ

end ECSolve.Chart.Input
