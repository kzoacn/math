import ECSolve.Lift
import ECIdentity.TateParameter

/-!
# The first variation of the multiplicative theta function at the node

The two input series can both vary. At order n their differences enter
only through the coefficients of 1, U, t U⁻¹ and t U².
-/

noncomputable section

namespace ECSolve.ThetaJet
open Finset PowerSeries ECIdentity ECIdentity.TateChange ECIdentity.TateAddition
  ECIdentity.Boxes

variable {K : Type*} [Field K] {n : ℕ} {t s : K⟦X⟧} {u v : K⟦X⟧ˣ} {x d e : K}

theorem const_inv (u : K⟦X⟧ˣ) :
    constantCoeff u⁻¹.val = (constantCoeff u.val)⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul,Units.inv_mul,map_one])

theorem inverse (h : Jet n u.val v.val x d) :
    Jet n u⁻¹.val v⁻¹.val x⁻¹ (-(d * x⁻¹ * x⁻¹)) := by
  obtain ⟨q,hq,h₀⟩ := h.tail
  refine ⟨by rw [const_inv,h.left], by rw [const_inv,h.right], -(q*u⁻¹.val*v⁻¹.val),?_,?_⟩
  · calc
      _ = (u.val - v.val) * (-(u⁻¹.val * v⁻¹.val)) := by
        rw [mul_neg, sub_mul, ← mul_assoc, Units.mul_inv, one_mul,
          mul_left_comm v.val, Units.mul_inv, mul_one, neg_sub]
      _ = _ := by rw [hq];ring
  · rw [map_neg,map_mul,map_mul,h₀,const_inv,const_inv,h.left,h.right]

def pair (t : K⟦X⟧) (u : K⟦X⟧ˣ) (j : ℕ) :=
  A t j * ((u⁻¹.val)^j - u.val^(j+1))

theorem expand (t : K⟦X⟧) (u : K⟦X⟧ˣ) (m : ℕ) :
    th m t u = ∑ j ∈ range (m+1), pair t u j := by
  rw [th,theta,pair_idx]
  refine sum_congr rfl fun j _ => ?_
  simp only [B_neg,B_pos,Nat.cast_one,one_mul,pair,zp,zpow_neg,zpow_natCast,
    ← inv_pow,Units.val_pow_eq_pow_val,zpow_add,zpow_one,Units.val_mul,pow_succ]
  ring

theorem pair_high (h : Jet n t s 0 d) (hu : Jet n u.val v.val x e)
    {j : ℕ} (hj : 2 ≤ j) : Jet n (pair t u j) (pair s v j) 0 0 := by
  have hl : 2 ≤ tri j := hj.trans (le_tri j)
  have hp := h.pow (tri j)
  rw [zero_pow (by omega : tri j ≠ 0),zero_pow (by omega : tri j - 1 ≠ 0), mul_zero,
    zero_mul] at hp
  have hv := ((inverse hu).pow j).sub (hu.pow (j+1))
  have ht := (Jet.fixed (n := n) (x := (-1:K⟦X⟧)^j) (a := (-1:K)^j)
    (by rw [map_pow,map_neg,map_one])).mul hp
  simpa [pair,A] using ht.mul hv

theorem first_pair (h : Jet n t s 0 d) (hu : Jet n u.val v.val x e) :
    Jet n (pair t u 1) (pair s v 1) 0 ((x^2 - x⁻¹)*d) := by
  have ht := (Jet.fixed (n := n) (x := (0:K⟦X⟧)) (map_zero _)).sub h
  have hq := ht.mul ((inverse hu).sub (hu.pow 2))
  simp only [zero_sub,sub_zero,zero_mul,add_zero] at hq
  simp only [pair,A_succ,A_zero,zero_add,pow_one,mul_one]
  rw [show (x^2 - x⁻¹)*d = -d * (x⁻¹ - x^2) by ring]
  exact hq

theorem finite (h : Jet n t s 0 d) (hu : Jet n u.val v.val x e) (m : ℕ) :
    Jet n (th (m+1) t u) (th (m+1) s v) (1-x) (-e+(x^2-x⁻¹)*d) := by
  rw [expand,expand]
  induction m with
  | zero =>
    have hj : Jet n (pair t u 0) (pair s v 0) (1-x) (-e) := by
      simpa [pair,A_zero] using
        (Jet.fixed (n := n) (x := (1:K⟦X⟧)) (map_one _)).sub hu
    simpa [sum_range_succ] using hj.add (first_pair h hu)
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ (pair s v)]
    simpa only [add_zero] using ih.add (pair_high h hu (j := m+1+1) (by omega))

theorem coeff_th {t : K⟦X⟧} (h : constantCoeff t = 0) (u : K⟦X⟧ˣ) (i m : ℕ) (hi : i ≤ m) :
    coeff i (thetaSeries t u) = coeff i (th m t u) := by
  apply (cut_eq_iff m _ _).mp _ i (Nat.lt_succ_of_le hi)
  rw [cut_theta h,th_map]

theorem theta (h : Jet n t s 0 d) (hu : Jet n u.val v.val x e) :
    Jet n (thetaSeries t u) (thetaSeries s v) (1-x) (-e+(x^2-x⁻¹)*d) := by
  have ht := finite h hu n
  refine Jet.of_coeff (by rw [theta_constant h.left,hu.left])
    (by rw [theta_constant h.right,hu.right]) (fun i hi => ?_) ?_
  · rw [coeff_th h.left u i (n+1) (by omega),coeff_th h.right v i (n+1) (by omega)]
    exact ht.lower i hi
  · rw [coeff_th h.left u n (n+1) (by omega),coeff_th h.right v n (n+1) (by omega)]
    exact ht.top

end ECSolve.ThetaJet
