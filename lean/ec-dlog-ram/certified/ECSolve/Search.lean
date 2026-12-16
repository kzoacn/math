import ECSolve.Gate
import ECIdentity.Search

/-!
# Multiplication chains and search in the odd part

Every scalar divisible by a chosen base can be split even when an intermediate
step returns to the origin. A single short-quotient weight now feeds the two
query trajectories which recover the period and the least logarithm.
-/

noncomputable section
namespace ECSolve.Frame

open ECIdentity ECIdentity.Search ECIdentity.Support ECIdentity.Division Finset

variable {A K : Type*} [AddCommGroup A] [Field K] (F : Frame A K)
    [DecidableEq K] (reg : F.Regular) (sp : F.Spans) (long : Long F.base)

include reg sp long in
theorem homogeneous_period {v : A} (hv : F.W v = 0) (n : ℕ) :
    F.X (n • v) = F.X v ^ (n^2) :=
  F.X_smul hv (F.avoid reg sp long hv (F.one ▸ one_ne_zero : F.W F.e ≠ 0))
    (F.avoid reg sp long (by rw [F.odd,hv,neg_zero]) (F.one ▸ one_ne_zero : F.W F.e ≠ 0)) n

theorem degree_mul {c b : ℕ} (hc : Odd c) (hb : Odd b) :
    formalDegree (c*b) = b^2 * formalDegree c + formalDegree b := by
  have ht := two_degree_add_one (hc.mul hb)
  have hl := two_degree_add_one hc
  have hr := two_degree_add_one hb
  have he : (c*b)^2 = 2 * (b^2 * formalDegree c + formalDegree b) + 1 := by
    calc
      _ = c^2 * b^2 := mul_pow _ _ _
      _ = (2 * formalDegree c + 1) * b^2 := by rw [hl]
      _ = 2 * (b^2 * formalDegree c) + b^2 := by ring
      _ = _ := by omega
  omega

include reg sp long in
theorem composition {m : ℕ} (hm : Odd m) {v : A} (hk : m • F.hom reg sp long v = 0)
    {c b : ℕ} (hc : Odd c) (hb : Odd b) :
    F.C (c*b) v = F.C c (b • v) * F.C b v := by
  have hz : F.W (m • v) = 0 := by rw [F.kernel reg sp long, map_nsmul, hk]
  by_cases hv : F.W v = 0
  · have h' : F.W (b • v) = 0 := by
      rw [F.kernel reg sp long, map_nsmul, (F.kernel reg sp long v).mp hv, smul_zero]
    rw [F.C_zero hv (hc.mul hb), F.C_zero h' hc,F.C_zero hv hb,
      F.homogeneous_period reg sp long hv,degree_mul hc hb,Nat.cast_mul,pow_add,pow_mul]
    ring
  have h' : F.W (m • b • v) = 0 := by
    rw [F.kernel reg sp long, map_nsmul, map_nsmul, smul_comm, hk, smul_zero]
  have hd := F.no_double_zero reg sp long hm hz
  apply mul_left_cancel₀ hv
  rw [← F.mul_odd reg sp long hd (hc.mul hb), mul_nsmul',
    F.mul_odd reg sp long (F.no_double_zero reg sp long hm h') hc, F.mul_odd reg sp long hd hb]
  ring

include reg sp long in
theorem split {m : ℕ} (hm : Odd m) {v : A} (hk : m • F.hom reg sp long v = 0)
    {c B : ℕ} (hc : Odd c) (hB : Odd B) (h : ℕ) :
    F.C (c * B^h) v = F.C c (B^h • v) * ∏ j ∈ range h, F.C B (B^j • v) := by
  have H : ∀ l : ℕ, F.C (B^l) v = ∏ j ∈ range l, F.C B (B^j • v) := by
    intro l
    induction l with
    | zero => rw [pow_zero, F.C_one, range_zero, prod_empty]
    | succ l ih =>
      rw [pow_succ', F.composition reg sp long hm hk hB hB.pow, ih, prod_range_succ, mul_comm]
  rw [F.composition reg sp long hm hk hc hB.pow,H]

def scan (a : ℕ → ℕ) (n : ℕ) (u : A) (i : ℕ) := F.mass a n (i • F.e-u)

theorem detects {a : ℕ → ℕ} {n : ℕ} (h0 : a 0 = 0) (hmono : ∀ i < n, a i ≤ a (i+1))
    (ho : ∀ i < n, Odd (a (i+1)-a i)) (hend : Odd (a n)) (hchar : (a n : K) ≠ 0)
    (hP : a n • F.base = 0) (u : A) (hQ : a n • F.hom reg sp long u = 0) :
    Detects F.base (F.hom reg sp long u) (F.scan a n u) := by
  have he : F.hom reg sp long F.e = F.base := F.base_point reg
  intro i
  have hk : a n • F.hom reg sp long (i • F.e-u) = 0 := by
    rw [map_sub,map_nsmul,he,smul_sub,smul_comm,hP,hQ,smul_zero,sub_zero]
  rw [scan,F.support reg sp long h0 hmono ho hend hchar _ hk,map_sub,map_nsmul,he,sub_eq_zero]

theorem search {a : ℕ → ℕ} {n : ℕ} (h0 : a 0 = 0) (hmono : ∀ i < n, a i ≤ a (i+1))
    (ho : ∀ i < n, Odd (a (i+1)-a i)) (hend : Odd (a n)) (hchar : (a n : K) ≠ 0)
    (hP : a n • F.base = 0) (u : A) (hQ : a n • F.hom reg sp long u = 0) :
    (∃! d, Trace (F.scan a n 0) (F.scan a n u) (a n) d) ∧
    ∀ d, Trace (F.scan a n 0) (F.scan a n u) (a n) d →
      Certified F.base (F.hom reg sp long u) (a n) d := by
  have h := F.detects reg sp long h0 hmono ho hend hchar hP 0 (by rw [map_zero,smul_zero])
  rw [map_zero] at h
  exact weighted_trajectory h (F.detects reg sp long h0 hmono ho hend hchar hP u hQ) hend.pos hP

end ECSolve.Frame
