import ECSolve.PaperLLLCostRate

/-! Height of rational Schur inversion. The recursive inverse has a common
denominator, so summing the terms in its upper corner costs only additive
height at each level. -/
namespace ECSolve.Gaussian.Gram.RatForm.LLL
open Integral Finset BinaryEC.Duplication
variable {d H K D E : ℕ} {q p : ℚ}

theorem rb_inv (h : RatBound q H) : RatBound q⁻¹ H := by
  constructor
  · rw [Rat.num_inv,Int.natAbs_mul,Int.natAbs_natCast]
    apply le_trans _ h.den
    have hs : q.num.sign.natAbs ≤ 1 := by
      cases q.num with
      | ofNat n => cases n <;> simp
      | negSucc n => exact le_rfl
    simpa using Nat.mul_le_mul_right q.den hs
  · rw [Rat.den_inv]
    split
    · exact one_le_pow₀ (by decide)
    · exact h.num

theorem rb_neg (h : RatBound q H) : RatBound (-q) H := by
  simpa using (show RatBound (-1) 0 by constructor <;> decide).mul h

theorem rb_sub (h : RatBound q H) (k : RatBound p K) :
    RatBound (q-p) (H+K+1) := by
  rw [sub_eq_add_neg]
  exact h.add (rb_neg k)

theorem rb_div (h : RatBound q H) (k : RatBound p K) :
    RatBound (q/p) (H+K) := by
  rw [div_eq_mul_inv]
  exact h.mul (rb_inv k)

theorem rb_abs (h : RatBound q H) : |q| ≤ 2^H := by
  apply le_trans (b := |(q.num:ℚ)|)
  · rw [← Rat.mul_den_eq_num,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℚ) q.den)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast q.den_pos)
  · exact_mod_cast (show |q.num| ≤ (2:ℤ)^H by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h.num)

theorem rb_sum (f : Fin d → ℚ) (h : ∀ i, RatBound (f i) H) :
    RatBound (∑ i, f i) ((H+1)*d) := by
  suffices ∀ s : Finset (Fin d), RatBound (∑ i ∈ s, f i) ((H+1)*s.card) by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,card_empty,mul_zero]; constructor <;> decide
  | @insert a s ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha,mul_add,mul_one]
    exact ((h a).add ih).mono (by omega)

theorem denom_le (a : V d) (h : ∀ i, RatBound (a i) H) :
    denom a ≤ 2^(H*d) := by
  apply le_trans (b := ∏ _ : Fin d, 2^H)
  · exact prod_le_prod fun i _ => (h i).den
  · simp [pow_mul]

structure Shared (q : ℚ) (D H : ℕ) : Prop where
  mag : |q| ≤ 2^H
  clear : ∃ z : ℤ, q * D = z

namespace Shared
theorem of_dvd (h : RatBound q H) (hd : q.den ∣ D) : Shared q D H := by
  refine ⟨rb_abs h,?_⟩
  obtain ⟨n,rfl⟩ := hd
  exact ⟨q.num*n,by rw [Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num]; push_cast; rfl⟩

theorem one (D H : ℕ) : Shared 1 D H :=
  ⟨by simpa using (one_le_pow₀ (n := H) (by decide : (1:ℚ) ≤ 2)),⟨D,by simp⟩⟩

theorem mono (h : Shared q D H) (hk : H ≤ K) : Shared q D K :=
  ⟨h.mag.trans (pow_le_pow_right₀ (by decide) hk),h.clear⟩

theorem neg (h : Shared q D H) : Shared (-q) D H := by
  obtain ⟨z,hz⟩ := h.clear
  exact ⟨by simpa using h.mag,⟨-z,by rw [neg_mul,hz,Int.cast_neg]⟩⟩

theorem add (h : Shared q D H) (k : Shared p D H) : Shared (q+p) D (H+1) := by
  obtain ⟨z,hz⟩ := h.clear
  obtain ⟨w,hw⟩ := k.clear
  refine ⟨(abs_add_le _ _).trans ?_,⟨z+w,by rw [add_mul,hz,hw,Int.cast_add]⟩⟩
  rw [pow_succ,mul_two]
  exact add_le_add h.mag k.mag

theorem mul (h : Shared q D H) (k : Shared p E K) : Shared (q*p) (D*E) (H+K) := by
  obtain ⟨z,hz⟩ := h.clear
  obtain ⟨w,hw⟩ := k.clear
  refine ⟨?_,⟨z*w,by rw [Nat.cast_mul,mul_mul_mul_comm,hz,hw,Int.cast_mul]⟩⟩
  rw [abs_mul,pow_add]
  exact mul_le_mul h.mag k.mag (abs_nonneg _) (by positivity)

theorem sum (f : Fin d → ℚ) (h : ∀ i, Shared (f i) D H) :
    Shared (∑ i, f i) D (H+d) := by
  choose z hz using fun i => (h i).clear
  refine ⟨(abs_sum_le_sum_abs _ _).trans ?_,⟨∑ i, z i,by simp [sum_mul,hz]⟩⟩
  apply (sum_le_sum fun i _ => (h i).mag).trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le)
    (by positivity)

theorem rb (h : Shared q D H) (hd : 0 < D) (he : D ≤ 2^K) : RatBound q (H+K) := by
  obtain ⟨z,hz⟩ := h.clear
  have hm : q = mkRat z D := by
    rw [Rat.mkRat_eq_divInt,Rat.divInt_eq_div,Int.cast_natCast]
    exact (eq_div_iff (by positivity)).mpr hz
  rw [hm]
  apply RatBound.of_mkRat _ (he.trans (Nat.pow_le_pow_right (by decide) (by omega))) hd
  have hh : |(z:ℚ)| ≤ 2^(H+K) := by
    rw [← hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℚ) D),pow_add]
    exact mul_le_mul h.mag (by exact_mod_cast he) (by positivity) (by positivity)
  have hi : |z| ≤ (2:ℤ)^(H+K) := by exact_mod_cast hh
  rw [← Int.natCast_natAbs] at hi
  exact_mod_cast hi
end Shared

theorem dual_shared (p : ℚ) (l : V d) (U : M d)
    (hu : ∀ i j, Shared (U i j) D H)
    (hp : Shared (1/p) E K) (hl : ∀ i, Shared (l i) E K) (i j : Fin (d+1)) :
    Shared (dualQ p l U i j) (D*E*E) (H+K+K+d+d+1) := by
  have h1 := Shared.one E K
  have hm (a b) := ((hu a b).mul (hl a)).mul (hl b)
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [dualQ,Fin.cons_zero,Fin.cons_succ]
  · apply Shared.add
    · simpa only [one_mul,mul_one] using (((Shared.one D H).mul hp).mul h1).mono
        (show H+K+K ≤ H+K+K+d+d by omega)
    exact Shared.sum _ fun a => Shared.sum _ (hm a)
  · rename_i b
    exact ((Shared.sum _ fun a => by simpa only [mul_one] using
      (((hu a b).mul (hl a)).mul h1)).neg).mono (by omega)
  · rename_i a
    exact ((Shared.sum _ fun b => by simpa only [mul_one] using
      (((hu a b).mul (hl b)).mul h1)).neg).mono (by omega)
  · rename_i a b
    simpa only [mul_one] using (((hu a b).mul h1).mul h1).mono
      (show H+K+K ≤ H+K+K+d+d+1 by omega)

def dualSize (d H : ℕ) := 32^d * (d+3) * (H+4)

theorem dual_rec (d H : ℕ) :
    dualSize d (10*H+6) + ((3*H+2)*(d+1)) + ((3*H+2)*(d+1)) + d+d+1 ≤
      dualSize (d+1) H := by
  unfold dualSize
  rw [pow_succ]
  have hp : 1 ≤ 32^d := one_le_pow₀ (by decide)
  nlinarith [Nat.mul_le_mul_right d hp,Nat.mul_le_mul_right H hp,
    Nat.mul_le_mul_right (d*H) hp]

theorem dual_common (A : M d) (h : ∀ i j, RatBound (A i j) H) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2^dualSize d H ∧
      ∀ i j, Shared ((dualData A).1 i j) D (dualSize d H) := by
  induction d generalizing H with
  | zero => exact ⟨1,by decide,one_le_pow₀ (by decide),fun i => Fin.elim0 i⟩
  | succ d ih =>
    have ha : RatBound (pivotQ A) H := h 0 0
    have hl (i) : RatBound (coeffQ A i) (3*H+2) := by
      unfold coeffQ
      exact (rb_div ((h _ _).add (h _ _)) ((show RatBound 2 1 by constructor <;> decide).mul
        ha)).mono (by omega)
    have hs (i j) : RatBound (schurQ A i j) (10*H+6) :=
      (rb_sub (h _ _) ((ha.mul (hl i)).mul (hl j))).mono (by omega)
    obtain ⟨D,hd,he,hu⟩ := ih _ hs
    let v : V (d+1) := Fin.cons (1 / pivotQ A) (coeffQ A)
    have hv (i) : RatBound (v i) (3*H+2) := by
      cases i using Fin.cases
      · simp only [v,Fin.cons_zero,one_div]
        exact (rb_inv ha).mono (by omega)
      · exact hl _
    let E := denom v
    have hw (i) : Shared (v i) E ((3*H+2)*(d+1)) :=
      Shared.of_dvd ((hv i).mono (Nat.le_mul_of_pos_right _ (by omega))) (dvd_prod_of_mem (fun j => (v j).den) (mem_univ i))
    have hE := denom_le v hv
    refine ⟨D*E*E,Nat.mul_pos (Nat.mul_pos hd (denom_pos v)) (denom_pos v),?_,?_⟩
    · apply (Nat.mul_le_mul (Nat.mul_le_mul he hE) hE).trans
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := dual_rec d H; omega)
    intro i j
    rw [dualData]
    simp only [materialMatrix_eq]
    exact (dual_shared _ (coeffQ A) _ hu (hw 0) (fun k => hw k.succ) i j).mono (dual_rec d H)

theorem dual_rb (A : M d) (h : ∀ i j, RatBound (A i j) H) (i j) :
    RatBound ((dualData A).1 i j) (dualSize d H + dualSize d H) := by
  obtain ⟨_,h1,h2,h3⟩ := dual_common A h
  exact (h3 i j).rb h1 h2

theorem bound_le (A : M d) (h : ∀ i j, RatBound (A i j) H) :
    bound A ≤ d + dualSize d H := by
  obtain ⟨_,_,_,h3⟩ := dual_common A h
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  apply Nat.ceil_le.mpr
  push_cast
  rw [add_comm d]
  exact (le_abs_self _).trans (Shared.sum _ fun i => h3 i i).mag

end ECSolve.Gaussian.Gram.RatForm.LLL
