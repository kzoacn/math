import ECSolve.PaperFiniteLift

/-! A common ball for top digits (§5.3). Follow one active coordinate,
allowing the dimension and its position to change at every step. -/
namespace ECSolve.ShortBox.Lifted
open Finset
variable {A H m g : ℕ} {y z : ℤ}

def digitLimit (A H : ℕ) := (1+A)*H.sqrt

theorem low_bound (v : Vec m) (u : Pair m)
    (hu : u ∈ fiber A (cutoff A m) (label A v)) (hh : cutoff A m ≤ H) (i : Fin m) :
    (v i - ((A:ℤ)^2+1)*quotient A v u i).natAbs ≤ digitLimit A H := by
  have hb := (mem_ball _ _).mp (mem_filter.mp hu).1
  have he := (single_le_sum (f := fun j => (u.1 j)^2 + (u.2 j)^2)
    (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)).trans
    (hb.trans (Int.ofNat_le.mpr hh))
  have hs (x : ℤ) (hx : x^2 ≤ H) : x.natAbs ≤ H.sqrt := by
    rw [Nat.le_sqrt,← sq,← Int.natAbs_pow,← Int.ofNat_le,Int.natAbs_of_nonneg (sq_nonneg _)]
    exact hx
  rw [digit v u hu i,add_sub_cancel_right]
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul,Int.natAbs_natCast,digitLimit,add_mul,one_mul]
  exact Nat.add_le_add (hs _ (by nlinarith [sq_nonneg (u.2 i)]))
    (Nat.mul_le_mul_left _ (hs _ (by nlinarith [sq_nonneg (u.1 i)])))

inductive Chain (A H : ℕ) : ℕ → ℤ → ℤ → Prop
  | stop (x : ℤ) : Chain A H 0 x x
  | step {m g : ℕ} (v : Vec m) (u : Pair m) (i : Fin m) {z : ℤ}
      (hu : u ∈ fiber A (cutoff A m) (label A v)) (hh : cutoff A m ≤ H)
      (tail : Chain A H g (quotient A v u i) z) : Chain A H (g+1) (v i) z

theorem Chain.error (h : Chain A H g y z) :
    (y - ((A:ℤ)^2+1)^g*z).natAbs * A^2 + digitLimit A H ≤
      (A^2+1)^g * digitLimit A H := by
  induction h with
  | stop => simp
  | @step m g v u i z hu hh tail ih =>
    let q := quotient A v u i
    let b := (A:ℤ)^2+1
    have he : v i - b^(g+1)*z = (v i - b*q) + b*(q - b^g*z) := by ring
    change (v i - b^(g+1)*z).natAbs * _ + _ ≤ _
    rw [he]
    apply (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)) _).trans
    rw [Int.natAbs_mul,show b.natAbs = A^2+1 by unfold b; norm_cast]
    have ht := Nat.mul_le_mul_left (A^2+1) ih
    have hl := Nat.mul_le_mul_right (A^2) (low_bound v u hu hh i)
    unfold b q
    rw [pow_succ (A^2+1)]
    linarith

def carry (A H : ℕ) := digitLimit A H / A^2 + 1

theorem Chain.distance (h : Chain A H g y z) (ha : 0 < A) :
    (y - ((A:ℤ)^2+1)^g*z).natAbs ≤ (A^2+1)^g * carry A H := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < A^2)
  apply (Nat.le_add_right _ _).trans h.error |>.trans
  rw [mul_assoc,mul_comm (carry A H)]
  exact Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ _ (by positivity)).le

theorem Chain.top (h : Chain A H g y z) (ha : 0 < A) :
    z.natAbs ≤ y.natAbs / (A^2+1)^g + carry A H := by
  let b := (A:ℤ)^2+1
  have he := Int.natAbs_sub_le y (y - b^g*z)
  rw [sub_sub_cancel,Int.natAbs_mul,Int.natAbs_pow,
    show b.natAbs = A^2+1 by unfold b; norm_cast] at he
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := (A^2+1)^g)
  refine he.trans_lt ?_
  rw [Nat.succ_eq_add_one,add_right_comm,mul_add]
  exact Nat.add_lt_add_of_lt_of_le (Nat.lt_mul_div_succ _ (by positivity)) (h.distance ha)

theorem Chain.output (h : Chain A H g y z) (ha : 0 < A) :
    y.natAbs ≤ (A^2+1)^g * (z.natAbs + carry A H) := by
  let b := (A:ℤ)^2+1
  have he := Int.natAbs_add_le (y - b^g*z) (b^g*z)
  rw [sub_add_cancel,Int.natAbs_mul,Int.natAbs_pow,
    show b.natAbs = A^2+1 by unfold b; norm_cast] at he
  rw [add_comm z.natAbs,mul_add]
  exact he.trans (Nat.add_le_add_right (h.distance ha) _)

variable {ι : Type*} [Fintype ι] {x t : ι → ℤ} {levels limits : ι → ℕ}

def topRadius (A H : ℕ) (levels limits : ι → ℕ) :=
  ∑ i, (limits i / (A^2+1)^levels i + carry A H)^2

theorem top_ball (ha : 0 < A) (h : ∀ i, Chain A H (levels i) (x i) (t i))
    (hx : ∀ i, (x i).natAbs ≤ limits i) :
    ∑ i, (t i)^2 ≤ (topRadius A H levels limits : ℤ) := by
  unfold topRadius
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  have he := ((h i).top ha).trans (Nat.add_le_add_right (Nat.div_le_div_right (hx i)) _)
  rw [← Int.natAbs_of_nonneg (sq_nonneg _),Int.natAbs_pow]
  exact Int.ofNat_le.mpr (Nat.pow_le_pow_left he 2)

theorem from_ball {V : ℕ} (ha : 0 < A) (h : ∀ i, Chain A H (levels i) (x i) (t i))
    (ht : ∑ i, (t i)^2 ≤ (V:ℤ)) (i : ι) :
    (x i).natAbs ≤ (A^2+1)^levels i * (V.sqrt + carry A H) := by
  have he := (single_le_sum (f := fun i => (t i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans ht
  apply ((h i).output ha).trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  rw [Nat.le_sqrt,← sq,← Int.natAbs_pow,← Int.ofNat_le,Int.natAbs_of_nonneg (sq_nonneg _)]
  exact he

/-- The two coordinates of a middle difference share at most 2g levels.
This estimate does not use the comparison indicators. -/
theorem product_bound {V : ℕ} (ha : 0 < A) (h : ∀ i, Chain A H (levels i) (x i) (t i))
    (ht : ∑ i, (t i)^2 ≤ (V:ℤ)) (i j : ι) (hl : levels i + levels j ≤ 2*g) :
    (x i * x j).natAbs ≤ ((A^2+1)^g)^2 * (V.sqrt + carry A H)^2 := by
  rw [Int.natAbs_mul]
  apply (Nat.mul_le_mul (from_ball ha h ht i) (from_ball ha h ht j)).trans
  rw [mul_mul_mul_comm,← pow_add,← sq,← pow_mul,mul_comm g 2]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hl)

end ECSolve.ShortBox.Lifted
