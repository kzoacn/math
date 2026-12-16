import ECSolve.PaperIntegrationCost
import Mathlib.GroupTheory.Exponent

/-! Deterministic order doubling. With an element of order m ≤ N,
at most m+1 candidates are zero or m-th roots of unity. A new
candidate either passes directly or contributes a strictly larger
least common multiple. No factorization of the field size is needed. -/
namespace ECSolve.NodeChoice
open Polynomial TraceRead
variable {F : Type*} [Field F] [DecidableEq F] {m N : ℕ} {x y : F}

def outsider (m : ℕ) (x : F) := decide (x ≠ 0 ∧ x^m ≠ 1)

theorem outside (pool : List F) (hp : pool.Nodup) (hl : m+2 ≤ pool.length) (hm : 0 < m) :
    ∃ y, pool.find? (outsider m) = some y ∧ y ≠ 0 ∧ y^m ≠ 1 := by
  cases he : pool.find? (outsider m) with
  | some y => exact ⟨y,rfl,by simpa [outsider] using List.find?_some he⟩
  | none =>
    let P : F[X] := X*(X^m-C 1)
    have hne : P ≠ 0 := mul_ne_zero X_ne_zero (X_pow_sub_C_ne_zero hm _)
    have hdeg : P.natDegree ≤ 1+m :=
      natDegree_mul_le.trans (by rw [natDegree_X,natDegree_X_pow_sub_C])
    exfalso
    apply hne
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P pool.toFinset _
      (by rw [List.toFinset_card_of_nodup hp]; omega)
    intro z hz
    by_contra hn
    simp only [P,eval_mul,eval_X,eval_sub,eval_pow,eval_C] at hn
    exact List.find?_eq_none.mp he z (List.mem_toFinset.mp hz)
      (decide_eq_true ⟨left_ne_zero_of_mul hn,sub_ne_zero.mp (right_ne_zero_of_mul hn)⟩)

def period (N : ℕ) (x : F) := (List.range N).find? (fun j => decide (x^(j+1) = 1))

theorem period_eq {i : ℕ} (h : period N x = some i) : orderOf x = i+1 ∧ i < N := by
  obtain ⟨he,j,hj,hji,hsmall⟩ := List.find?_eq_some_iff_getElem.mp h
  simp only [List.getElem_range,List.length_range] at hji hj hsmall
  subst j
  refine ⟨(orderOf_eq_iff (by omega)).mpr ⟨of_decide_eq_true he,?_⟩,hj⟩
  rintro (_|a) ha ha'
  · omega
  simpa using hsmall a (by omega)

theorem passed (hx : x ≠ 0) (h : period N x = none) : Geometric.test N x = true := by
  apply (Geometric.test_iff x).mpr
  exact ⟨hx,fun i hi he => List.find?_eq_none.mp h i (List.mem_range.mpr hi)
    (decide_eq_true he)⟩

omit [DecidableEq F] in
theorem doubles {r : ℕ} (hm : 0 < m) (hr : 0 < r) (h : ¬r ∣ m) :
    2*m ≤ Nat.lcm m r := by
  have hl := Nat.lcm_pos hm hr
  obtain ⟨a,ha⟩ := Nat.dvd_lcm_left m r
  have ht : 2 ≤ a := by
    by_contra! hlt
    interval_cases a
    · simp [ha] at hl
    · apply h
      simpa [ha] using Nat.dvd_lcm_right m r
  rw [ha,mul_comm 2]
  exact Nat.mul_le_mul_left _ ht

def merge (x y : F) (m r : ℕ) :=
  x ^ (m / Nat.factorizationLCMLeft m r) * y ^ (r / Nat.factorizationLCMRight m r)

omit [DecidableEq F] in
theorem merge_eq {r : ℕ} (hx : orderOf x = m) (hy : orderOf y = r)
    (hm : 0 < m) (hr : 0 < r) : orderOf (merge x y m r) = Nat.lcm m r := by
  subst m r
  exact (Commute.all x y).orderOf_mul_pow_eq_lcm hm.ne' hr.ne'


/-- The charge covers two bounded scans, arithmetic and trial division
of the two orders (each at most N) to split their prime powers.
As for Integration.generator, a field power is one operation.
The trial division tariff refers to the order split, not the runtime
of mathlib factorization on a particular Lean evaluator. -/
def roundWork (N : ℕ) := 200*(N+2)

def grow (N : ℕ) (pool : List F) : ℕ → F → ℕ → Run F
  | 0,x,_ => ⟨x,3⟩
  | t+1,x,m =>
    if N < m then ⟨x,3⟩ else
    let y := (pool.find? (outsider m)).getD 0
    match period N y with
    | none => ⟨y,roundWork N⟩
    | some i =>
      let r := grow N pool t (merge x y m (i+1)) (Nat.lcm m (i+1))
      ⟨r.val,r.cost+roundWork N⟩

theorem large (hx : orderOf x = m) (h : N < m) : Geometric.test N x = true := by
  apply (Geometric.test_iff x).mpr
  constructor
  · rintro rfl
    rw [orderOf_zero] at hx
    omega
  intro i hi he
  have := orderOf_le_of_pow_eq_one (Nat.succ_pos i) he
  omega

theorem grow_spec (pool : List F) (hp : pool.Nodup) (hl : pool.length = N+2)
    (t : ℕ) (hx : orderOf x = m) (hm : 0 < m) (ht : N < 2^t*m) :
    Geometric.test N (grow N pool t x m).val = true ∧
    (grow N pool t x m).cost ≤ 3+t*roundWork N := by
  induction t generalizing x m with
  | zero =>
    simp only [pow_zero,one_mul] at ht
    exact ⟨large hx ht,by simp [grow]⟩
  | succ t ih =>
    rw [grow]
    split
    next h => exact ⟨large hx h, Nat.le_add_right _ _⟩
    next h =>
      obtain ⟨y,he,hy,hne⟩ := outside pool hp (by omega : m+2 ≤ pool.length) hm
      rw [he]
      dsimp only [Option.getD_some]
      cases hi : period N y with
      | none => exact ⟨passed hy hi, by dsimp only; rw [Nat.succ_mul]; omega⟩
      | some i =>
        have hr := (period_eq hi).1
        have hd := doubles hm (Nat.succ_pos i) (fun hdiv => hne
          (orderOf_dvd_iff_pow_eq_one.mp (by rw [hr]; exact hdiv)))
        have ht' : N < 2^t * Nat.lcm m (i+1) := by
          rw [pow_succ,mul_assoc] at ht
          exact ht.trans_le (Nat.mul_le_mul_left _ hd)
        obtain ⟨hg,hc⟩ := ih (merge_eq hx hr hm (Nat.succ_pos i))
          (Nat.lcm_pos hm (Nat.succ_pos i)) ht'
        exact ⟨hg,by dsimp only; rw [Nat.succ_mul]; omega⟩

def choose (N : ℕ) (pool : List F) : Run F :=
  let g := grow N (pool.take (N+2)) (Nat.clog 2 (N+1)) 1 1
  ⟨g.val,g.cost+4*(N+2)⟩

def work (N : ℕ) := 3+Nat.clog 2 (N+1)*roundWork N+4*(N+2)

theorem choose_spec (pool : List F) (hp : pool.Nodup) (hl : N+2 ≤ pool.length) :
    (choose N pool).val ≠ 0 ∧ Geometric.Separated (choose N pool).val N ∧
    (choose N pool).cost ≤ work N := by
  obtain ⟨he,hc⟩ := grow_spec (pool.take (N+2)) (hp.sublist (List.take_sublist _ _))
    (List.length_take_of_le hl) (Nat.clog 2 (N+1)) orderOf_one (by decide)
    (by rw [mul_one]; exact Nat.le_pow_clog (by decide) _)
  obtain ⟨hx,hs⟩ := Geometric.separated_of_test he
  exact ⟨hx,hs,Nat.add_le_add_right hc _⟩

end ECSolve.NodeChoice

namespace ECSolve.NodeChoice
open Real Filter ECIdentity.Rate SizeRate TraceCRT.BinaryPT
variable {N : ℕ → ℕ} {a : ℝ}

theorem work_rate (h : ScaleRate N a) (ha : 0 < a) :
    ScaleRate (fun n => work (N n)) a := by
  have hs := succ_rate h ha.le
  have ht : Tendsto (fun n => N n+1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    have he := (fixed (b+1) (by omega)).lim.eventually_lt hs.lim ha
    filter_upwards [he,eventually_gt_atTop 1] with n hn h₁
    have he' := (div_lt_div_iff_of_pos_right (zero_lt_one.trans_le (scale_ge_one h₁))).mp hn
    have hb : b+1 < N n+1 := by
      exact_mod_cast (Real.logb_lt_logb_iff (by norm_num : (1:ℝ) < 2)
        (by positivity : (0:ℝ) < ↑(b+1 : ℕ)) (by positivity : (0:ℝ) < ↑(N n+1 : ℕ))).mp he'
    omega
  have hc : ScaleRate (fun n => Nat.clog 2 (N n+1)) 0 := by
    refine ⟨fun n hn => Nat.clog_pos (by decide) (by have := h.pos n hn; omega),?_⟩
    have he := (clog_log_ratio.comp ht).mul hs.lim
    rw [zero_mul] at he
    apply he.congr'
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hx := zero_lt_one.trans_le (log₂_ge_one (by have := h.pos n hn; omega : 1 < N n+1))
    simp only [Function.comp_apply]
    rw [← mul_div_assoc,div_mul_cancel₀ _ hx.ne']
  have hz := add_left h (fixed 2) ha.le
  exact add_left (add_right (fixed 3) (mul_right hc (mul_right (fixed 200) hz)) ha.le)
    (mul_right (fixed 4) hz) le_rfl

end ECSolve.NodeChoice
