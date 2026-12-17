import ECSolve.Seeds
import ECSolve.TraceReadDense
import Mathlib.Data.Finset.Sort

/-!
# A short deterministic scan for separated nodal parameters

A trial is rejected at zero, minus one, a cube root of unity, or upon
collision with a retained parameter or its reciprocal. A polynomial of
degree at most five plus twice the number retained vanishes on the entire
trial list. Thus two trials per column and four more suffice.

The scan itself requires only field sums, products and zero tests. Its
counter uses the field cell and list cell convention of TraceRead.Run.
-/

namespace ECSolve.Family

open Chart ECIdentity.NodalDet TraceRead Polynomial

variable {ι K : Type*} [Field K]

namespace Sieve

def test (x : K) : List K → Run K
  | [] => ⟨x * (x*x*x-1) * (x+1), 12⟩
  | y :: ys =>
    let t := test x ys
    ⟨(x-y) * (1-x*y) * t.val, t.cost + 11⟩

theorem test_cost (x : K) (ys : List K) : (test x ys).cost = 12 + 11 * ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [test,List.length_cons,ih]; omega

theorem test_seed {x : K} {ys : List K} (h : (test x ys).val ≠ 0) : Seed x := by
  induction ys with
  | nil =>
    change x * (x*x*x-1) * (x+1) ≠ 0 at h
    have ht := right_ne_zero_of_mul (left_ne_zero_of_mul h)
    rw [show x*x*x-1 = -(1-x)*(x^2+x+1) by ring] at ht
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul h),
      neg_ne_zero.mp (left_ne_zero_of_mul ht),right_ne_zero_of_mul h,right_ne_zero_of_mul ht⟩
  | cons y ys ih => exact ih (right_ne_zero_of_mul h)

theorem test_sep {x y : K} {ys : List K} (h : (test x ys).val ≠ 0) (hy : y ∈ ys)
    (hs : Seed y) : nodalX x ≠ nodalX y := by
  have hh : (x-y)*(1-x*y) ≠ 0 := by
    induction ys with
    | nil => contradiction
    | cons z ys ih =>
      rcases List.mem_cons.mp hy with rfl|ht
      · exact left_ne_zero_of_mul h
      exact ih (right_ne_zero_of_mul h) ht
  have hu := (test_seed h).unit
  rw [← sub_ne_zero,nodalX_difference _ _ (sub_ne_zero.mp hs.unit).symm (sub_ne_zero.mp hu).symm,
    mul_comm y x]
  exact div_ne_zero hh (mul_ne_zero (pow_ne_zero _ hs.unit) (pow_ne_zero _ hu))

private noncomputable def obstruction : List K → K[X]
  | [] => X * (X^3 - C 1) * (X - C (-1))
  | y :: ys => (X - C y) * (1-X*C y) * obstruction ys

private theorem eval_obstruction (x : K) (ys : List K) :
    (obstruction ys).eval x = (test x ys).val := by
  induction ys with
  | nil => simp [obstruction,test,pow_succ]
  | cons y ys ih => simp [obstruction,test,ih,mul_comm y x]

private theorem obstruction_ne (ys : List K) : obstruction ys ≠ 0 := by
  induction ys with
  | nil =>
    exact mul_ne_zero
      (mul_ne_zero X_ne_zero (monic_X_pow_sub_C (1:K) (by decide : (3:ℕ) ≠ 0)).ne_zero)
      (X_sub_C_ne_zero _)
  | cons y ys ih =>
    have he : (1-X*C y) ≠ 0 := by
      intro h
      have := congrArg (Polynomial.eval 0) h
      simp at this
    exact mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) he) ih

private theorem obstruction_degree (ys : List K) :
    (obstruction ys).natDegree ≤ 2 * ys.length + 5 := by
  induction ys with
  | nil =>
    rw [obstruction]
    refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans ?_)
    rw [natDegree_X_sub_C,natDegree_X,natDegree_X_pow_sub_C]
    exact le_rfl
  | cons y ys ih =>
    have hh : (1-X*C y).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    have hp : ((X-C y)*(1-X*C y)).natDegree ≤ 1+1 :=
      natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_sub_C y).le hh)
    rw [obstruction,List.length_cons]
    exact natDegree_mul_le.trans ((Nat.add_le_add hp ih).trans (by omega))

variable [DecidableEq K]

/-- Retain one representative of each available admissible abscissa. -/
def scan : List K → Run (List K)
  | [] => ⟨[], 2⟩
  | x :: xs =>
    let r := scan xs
    let t := test x r.val
    ⟨if t.val ≠ 0 then x :: r.val else r.val, r.cost + t.cost + 8⟩

theorem scan_short (pool : List K) : (scan pool).val.length ≤ pool.length := by
  induction pool with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [scan,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    exact Nat.le_succ_of_le ih

theorem scan_cost (pool : List K) :
    (scan pool).cost ≤ 2 + pool.length * (11 * pool.length + 20) := by
  induction pool with
  | nil => exact le_rfl
  | cons x xs ih =>
    have hs := scan_short xs
    simp only [scan,test_cost,List.length_cons,add_mul,mul_add,one_mul,mul_one] at ih ⊢
    omega

theorem scan_seed (pool : List K) {x : K} (hx : x ∈ (scan pool).val) : Seed x := by
  induction pool with
  | nil => contradiction
  | cons y ys ih =>
    simp only [scan] at hx
    split at hx
    next h =>
      rcases List.mem_cons.mp hx with rfl|hh
      · exact test_seed h
      exact ih hh
    exact ih hx

theorem scan_nodup (pool : List K) : ((scan pool).val.map nodalX).Nodup := by
  induction pool with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [scan]
    split
    next h =>
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih⟩
      intro hh
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hh
      exact test_sep h hy (scan_seed xs hy) he.symm
    exact ih

theorem scan_zero (pool : List K) {x : K} (hx : x ∈ pool) : (test x (scan pool).val).val = 0 := by
  induction pool with
  | nil => contradiction
  | cons y ys ih =>
    simp only [scan]
    split
    · rcases List.mem_cons.mp hx with rfl|ht
      · simp [test]
      simp [test,ih ht]
    next h =>
      rcases List.mem_cons.mp hx with rfl|ht
      · exact not_not.mp h
      exact ih ht

theorem scan_bound (pool : List K) (hn : pool.Nodup) :
    pool.length ≤ 2 * (scan pool).val.length + 5 := by
  by_contra! h
  apply obstruction_ne (scan pool).val
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (List.nodup_iff_injective_get.mp hn)
  · intro i
    rw [eval_obstruction]
    exact scan_zero pool (pool.get_mem _)
  rw [Fintype.card_fin]
  exact (obstruction_degree _).trans_lt h

end Sieve

section Assign

/-- Slot numbers give the ordering of a previously computed table. -/
def assign (table : List K) (slot : ι → ℕ) (i : ι) : K :=
  (table[slot i]?).getD 0

theorem assign_get {table : List K} {slot : ι → ℕ} {i : ι} (h : slot i < table.length) :
    assign table slot i = table[slot i] := by
  rw [assign,List.getElem?_eq_getElem h]
  rfl

variable [DecidableEq K]

theorem scan_seeds (o : ι) (pool : List K) (hn : pool.Nodup) (slot : ι → ℕ)
    (hinj : Function.Injective slot) (hh : ∀ i, 2 * slot i + 6 ≤ pool.length) :
    Seeds (assign (Sieve.scan pool).val slot) o := by
  have hl (i : ι) : slot i < (Sieve.scan pool).val.length := by
    have := Sieve.scan_bound pool hn
    have := hh i
    omega
  have hs (i : ι) : Seed (assign (Sieve.scan pool).val slot i) := by
    rw [assign_get (hl i)]
    exact Sieve.scan_seed _ (List.getElem_mem _)
  refine ⟨hs _,fun i => (hs i).live,fun i => (hs i).unit,
    fun i => (add_comm (1:K) _).symm ▸ (hs i).second,?_⟩
  intro i j hij he
  have hk (i : ι) : slot i < ((Sieve.scan pool).val.map nodalX).length := by
    rw [List.length_map]
    exact hl i
  apply hij
  apply hinj
  apply (Sieve.scan_nodup pool).getElem_inj_iff (hi := hk i) (hj := hk j) |>.mp
  rwa [List.getElem_map,List.getElem_map,← assign_get (hl i),← assign_get (hl j)]

variable [Fintype ι] [LinearOrder ι]

/-- Assign rows in increasing order of column index. -/
def pick (ι : Type*) [Fintype ι] [LinearOrder ι] (pool : List K) : ι → K :=
  assign (Sieve.scan pool).val (fun i => (Finset.univ.sort (· ≤ ·)).idxOf i)

theorem pick_seeds (o : ι) (pool : List K) (hn : pool.Nodup)
    (hl : 2 * Fintype.card ι + 4 ≤ pool.length) : Seeds (pick ι pool) o := by
  have hm (i : ι) : i ∈ Finset.univ.sort (· ≤ ·) := by simp
  apply scan_seeds o pool hn
  · exact fun i _ he => (List.idxOf_inj (hm i)).mp he
  intro i
  have hi := List.idxOf_lt_length_of_mem (hm i)
  rw [Finset.length_sort,Finset.card_univ] at hi
  omega

end Assign

theorem seeds_of_card [Fintype K] [Fintype ι] [LinearOrder ι] (o : ι)
    (hq : 2 * Fintype.card ι + 4 ≤ Fintype.card K) :
    ∃ z : ι → K, Seeds z o := by
  classical
  let n := 2 * Fintype.card ι + 4
  let g := (Fin.castLEEmb hq).trans (Fintype.equivFin K).symm.toEmbedding
  let pool := (List.finRange n).map g
  exact ⟨_,pick_seeds o pool ((List.nodup_finRange n).map g.injective)
    (by simp [pool,n])⟩

end ECSolve.Family
