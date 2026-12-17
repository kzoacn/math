import ECSolve.TraceReadDenseCost
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Testing vanishing on a torsion polynomial

Every linear factor of `g` divides `f` if and only if `g` divides
`f ^ n` for `n ≥ natDegree g`, including when `g` has repeated factors.
The program takes the length of the coefficient list as its exponent and
reduces after every multiplication. No factorization enters the program.
-/

namespace ECSolve.TraceRead

open Polynomial

variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L]

theorem vanishing_iff {g f : K[X]} {n : ℕ} (hg : g ≠ 0) (hn : g.natDegree ≤ n) :
    g ∣ f ^ n ↔ ∀ x : L, aeval x g = 0 → aeval x f = 0 := by
  constructor
  · intro h x hx
    have hz := aeval_eq_zero_of_dvd_aeval_eq_zero h hx
    rw [_root_.map_pow] at hz
    exact eq_zero_of_pow_eq_zero hz
  intro h
  let ι := algebraMap K L
  have hsplit := IsAlgClosed.splits (g.map ι)
  have hu : IsUnit (C (g.map ι).leadingCoeff) := isUnit_C.mpr
    (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (map_ne_zero hg)))
  have hprod : ((g.map ι).roots.map fun x => X - C x).prod ∣
      ((g.map ι).roots.map (Function.const L (f.map ι))).prod := by
    apply Multiset.prod_dvd_prod_of_dvd
    intro x hx
    apply dvd_iff_isRoot.mpr
    have hr := isRoot_of_mem_roots hx
    simp only [Function.const, IsRoot.def, eval_map, ι, ← aeval_def] at hr ⊢
    exact h x hr
  rw [Multiset.map_const, Multiset.prod_replicate, ← hsplit.natDegree_eq_card_roots,
    natDegree_map] at hprod
  rw [← map_dvd_map' ι, Polynomial.map_pow]
  conv_lhs => rw [hsplit.eq_prod_roots]
  simpa only [one_mul] using mul_dvd_mul (hu.dvd (a := 1))
    (hprod.trans (pow_dvd_pow _ hn))

theorem exists_geometric_root {g : K[X]} (hg : g ≠ 0) (hp : 0 < g.natDegree) :
    ∃ x : L, aeval x g = 0 := by
  have hd : (g.map (algebraMap K L)).degree ≠ 0 := by
    rw [degree_map, degree_eq_natDegree hg]
    exact_mod_cast hp.ne'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hd
  exact ⟨x, by rwa [aeval_def, eval₂_eq_eval_map]⟩

namespace Dense

variable [DecidableEq K]

def powRem (g f : List K) : ℕ → Run (List K)
  | 0 => rem [1] g
  | n + 1 =>
    let t := powRem g f n
    let u := mul t.val f
    let r := rem u.val g
    ⟨r.val, t.cost + u.cost + r.cost + 8⟩

theorem decode_powRem (g f : List K) (n : ℕ) :
    decode (powRem g f n).val = decode f ^ n % decode g := by
  induction n with
  | zero => simp [powRem]
  | succ n ih =>
    simp only [powRem, decode_rem, decode_mul, ih, pow_succ]
    apply mod_eq_of_dvd_sub
    refine ⟨-(decode f ^ n / decode g * decode f), ?_⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    ring

theorem length_powRem (g f : List K) (n : ℕ) (hg : decode g ≠ 0) :
    (powRem g f n).val.length ≤ g.length := by
  have hd := ((natDegree_lt_iff_degree_lt hg).mpr (degree_lt_length g)).le
  cases n with
  | zero => exact (length_rem [1] g hg).trans hd
  | succ n => exact (length_rem _ g hg).trans hd

def vanishes (g f : List K) : Run Bool :=
  let t := powRem g f g.length
  let r := lead t.val
  ⟨r.val.isNone, t.cost + r.cost + 2 * g.length + 6⟩

theorem vanishes_iff (g f : List K) (hg : decode g ≠ 0) :
    (vanishes g f).val = true ↔ ∀ x : L, aeval x (decode g) = 0 → aeval x (decode f) = 0 := by
  have hd := ((natDegree_lt_iff_degree_lt hg).mpr (degree_lt_length g)).le
  simp only [vanishes, Option.isNone_iff_eq_none, lead_none, decode_powRem,
    EuclideanDomain.mod_eq_zero, vanishing_iff L hg hd]

theorem cost_powRem {g f : List K} (hg : decode g ≠ 0) {D : ℕ} (hD : g.length ≤ D)
    (hf : f.length ≤ D) (n : ℕ) :
    (powRem g f n).cost ≤ (n + 1) * (400 * (D + 1)^2) := by
  induction n with
  | zero =>
    rw [powRem]
    have hr := cost_rem [1] g
    simp only [List.length_cons, List.length_nil] at hr
    nlinarith [Nat.zero_le D, Nat.zero_le (D^2)]
  | succ n ih =>
    have ht := (length_powRem g f n hg).trans hD
    have hm := (cost_mul (powRem g f n).val f).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show
        (powRem g f n).val.length + f.length + 1 ≤ 2 * (D + 1) by omega) 2))
    have hl := length_mul (powRem g f n).val f
    have hr := (cost_rem (mul (powRem g f n).val f).val g).trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (show (mul (powRem g f n).val f).val.length + 1 ≤
        2 * (D + 1) by omega)) (Nat.succ_le_succ hD))
    simp only [powRem]
    nlinarith [Nat.zero_le D, Nat.zero_le (D^2)]

theorem cost_vanishes {g f : List K} (hg : decode g ≠ 0) {D : ℕ} (hD : g.length ≤ D)
    (hf : f.length ≤ D) : (vanishes g f).cost ≤ 500 * (D + 1)^3 := by
  have ht := (cost_powRem hg hD hf g.length).trans (Nat.mul_le_mul_right _
    (Nat.succ_le_succ hD))
  have hl := (length_powRem g f g.length hg).trans hD
  simp only [vanishes, cost_lead]
  nlinarith [Nat.zero_le D, Nat.zero_le (D^2), Nat.zero_le (D^3)]

end Dense
end ECSolve.TraceRead
