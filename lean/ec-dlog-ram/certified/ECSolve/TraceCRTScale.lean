import ECSolve.TraceCRTPadding
import Mathlib.Data.Nat.Sqrt

/-!
# A computable scale for square-root subexponential time

For n = 3 + ceil(log₂ q), let h be the ceiling of the square root of
n times ceil(log₂ n). The padding length is S = 2^h. Both S in binary
and the numerical value h are polynomially bounded in the input length
in the senses needed for the initial stage.
-/

namespace ECSolve.TraceCRT.BinaryPT

variable {I : Type} {X : I → Tree} {x q : I → ℕ}

private def sqrtState (x j : ℕ) : ℕ :=
  x.sqrt - x.sqrt % (2 ^ (x.size - j))

private theorem sqrtState_zero (x : ℕ) : sqrtState x 0 = 0 := by
  have h : x.sqrt < 2 ^ x.size := (Nat.sqrt_le_self x).trans_lt (Nat.lt_size_self _)
  rw [sqrtState, Nat.sub_zero, Nat.mod_eq_of_lt h, Nat.sub_self]

private theorem sqrtState_end (x : ℕ) : sqrtState x x.size = x.sqrt := by
  rw [sqrtState, Nat.sub_self, pow_zero, Nat.mod_one, Nat.sub_zero]

private theorem sqrtState_step (x j : ℕ) (hj : j < x.size) :
    let z := sqrtState x j + 2 ^ (x.size - (j+1))
    (if z ^ 2 ≤ x then z else sqrtState x j) = sqrtState x (j+1) := by
  let a := 2 ^ (x.size - (j+1))
  let r := x.sqrt % (a * 2)
  have ha : 0 < a := Nat.pow_pos (by decide)
  have hr : r < a * 2 := Nat.mod_lt _ (Nat.mul_pos ha (by decide))
  have hle : r ≤ x.sqrt := Nat.mod_le _ _
  have hmod : r % a = x.sqrt % a := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  have he : 2 ^ (x.size - j) = a * 2 := by
    rw [show x.size - j = x.size - (j+1) + 1 by omega, pow_succ]
  dsimp only [sqrtState]
  simp only [he, ← Nat.le_sqrt']
  rw [← hmod]
  change (if x.sqrt - r + a ≤ x.sqrt then x.sqrt - r + a else x.sqrt - r) =
    x.sqrt - r % a
  split
  · rw [Nat.mod_eq_sub_mod (show a ≤ r by omega),
      Nat.mod_eq_of_lt (show r - a < a by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show r < a by omega)]

/-- An integer square root by a most-significant-bit-first search.
Exactly x.size candidate bits suffice even for exponentially large x. -/
theorem P.nsqrt (hx : P X x) : P X (fun i => (x i).sqrt) := by
  refine (hx.size.loop hx.bitSize (fun i j => sqrtState (x i) j) ?_ ?_ ?_).congr
    fun i => sqrtState_end _
  · obtain ⟨d, hd⟩ := hx.width
    refine ⟨d, fun i j _ => le_trans ?_ (hd i)⟩
    exact Nat.succ_le_succ (Nat.size_le_size
      ((Nat.sub_le _ _).trans (Nat.sqrt_le_self _)))
  · exact (P.const X (0 : ℕ)).congr fun _ => (sqrtState_zero _).symm
  · intro J Y σ hσ j hj hp hst
    have hu := hx.pull hσ
    have hpow := (P.const Y 2).npow (hu.size.nsub hp.succ)
      (hu.bitSize.sub (fun t => j t + 1))
    have hz := hst.nadd hpow
    exact (((hz.npow_const 2).nle hu).ite hz hst).congr fun t => sqrtState_step _ _ (hj t)

def ceilSqrt (x : ℕ) : ℕ := if x.sqrt ^ 2 = x then x.sqrt else x.sqrt + 1

theorem ceilSqrt_le_succ (x : ℕ) : ceilSqrt x ≤ x.sqrt + 1 := by
  unfold ceilSqrt
  split <;> omega

theorem le_ceilSqrt_sq (x : ℕ) : x ≤ ceilSqrt x ^ 2 := by
  unfold ceilSqrt
  split
  next h => exact h.ge
  next => exact (Nat.lt_succ_sqrt' x).le

theorem ceilSqrt_le_iff {x k : ℕ} : ceilSqrt x ≤ k ↔ x ≤ k ^ 2 := by
  constructor
  · intro h
    exact (le_ceilSqrt_sq x).trans (Nat.pow_le_pow_left h 2)
  · intro h
    rcases h.eq_or_lt with heq | hlt
    · rw [heq, ceilSqrt, Nat.sqrt_eq', if_pos rfl]
    · exact (ceilSqrt_le_succ _).trans (Nat.sqrt_lt'.mpr hlt)

theorem P.ceilSqrt (hx : P X x) : P X (fun i => ceilSqrt (x i)) :=
  ((hx.nsqrt.npow_const 2).eq hx).ite hx.nsqrt hx.nsqrt.succ

theorem Small.ceilSqrt (hx : Small X x) : Small X (fun i => ceilSqrt (x i)) :=
  hx.sqrt.succ.mono fun _ => ceilSqrt_le_succ _

def bitSpan (q : ℕ) : ℕ := 3 + Nat.clog 2 q

def scalePower (n : ℕ) : ℕ := ceilSqrt (n * Nat.clog 2 n)

def scaleBudget (q : ℕ) : ℕ := 2 ^ scalePower (bitSpan q)

theorem bitSpan_gt_one (q : ℕ) : 1 < bitSpan q := by unfold bitSpan; omega

theorem scalePower_le (n : ℕ) : scalePower n ≤ n := by
  rw [scalePower, ceilSqrt_le_iff, pow_two]
  exact Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)

theorem clog_le_scalePower (n : ℕ) : Nat.clog 2 n ≤ scalePower n := by
  have hc : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h : Nat.clog 2 n ^ 2 ≤ scalePower n ^ 2 :=
    (Nat.pow_two _).le.trans ((Nat.mul_le_mul_right _ hc).trans (le_ceilSqrt_sq _))
  exact le_of_not_gt fun hlt => h.not_gt (Nat.pow_lt_pow_left hlt (by decide))

theorem bitSpan_le_budget (q : ℕ) : bitSpan q ≤ scaleBudget q :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (clog_le_scalePower _))

theorem P.bitSpan (hq : P X q) : P X (fun i => bitSpan (q i)) :=
  (P.const X 3).nadd hq.clog_two

theorem P.bitSpan_small (hq : P X q) : Small X (fun i => BinaryPT.bitSpan (q i)) :=
  (Small.const X 3).add hq.small_clog_two

theorem P.scalePower (hx : P X x) : P X (fun i => scalePower (x i)) :=
  (hx.nmul hx.clog_two).ceilSqrt

theorem Small.scalePower (hx : Small X x) : Small X (fun i => scalePower (x i)) :=
  hx.mono fun _ => scalePower_le _

theorem P.scaleBudget (hq : P X q) : P X (fun i => scaleBudget (q i)) :=
  (P.const X 2).npow hq.bitSpan.scalePower hq.bitSpan_small.scalePower

/-- This is an enlarged input only inside the computation. The prelude
needed to construct it from X is justified by P.scaleBudget. -/
def scaled (X : I → Tree) (q : I → ℕ) := padded X (fun i => scaleBudget (q i))

theorem P.scaled {A : I → Type} [∀ i, Pack (A i)] {v : ∀ i, A i}
    (hv : P X v) (q : I → ℕ) : P (BinaryPT.scaled X q) v :=
  hv.pad _

theorem Small.scaled (hx : Small X x) (q : I → ℕ) :
    Small (BinaryPT.scaled X q) x := hx.pad _

theorem Sub.scaled (X : I → Tree) (q : I → ℕ) :
    Sub X (BinaryPT.scaled X q) id := Sub.pad X _

theorem Small.scaleBudget (X : I → Tree) (q : I → ℕ) :
    Small (BinaryPT.scaled X q) (fun i => scaleBudget (q i)) :=
  Small.padding X _

#print axioms P.nsqrt
#print axioms P.scaleBudget

end ECSolve.TraceCRT.BinaryPT
