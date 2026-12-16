import ECIdentity.ExplicitPowers
import Mathlib.Tactic.Linarith

/-!
# Bounds on the explicit powers of a single ordinary or quotient factor

All estimates are on the full finite index boxes, including monomials
whose t-degree is larger than the truncation cutoff. In the quotient
boxes the shift exponent can be of order bK. It is multiplied by a
coordinate of v before it enters a base exponent.
-/

namespace ECIdentity.PowerBudget

open Finset ECIdentity.Joint ECIdentity.ExplicitPowers
open ECIdentity.Boxes (spanIdx)
open ECIdentity.Duplication (degree twice_degree)
open ECIdentity.Scales (chooseTwo twice_chooseTwo)

variable {ι : Type*} {K B H b a : ℕ} {l : ℤ} {m : Fin 4} {p : Triple}

section Scales

variable [Fintype ι] {v : ι → ℤ}

theorem coordinate (hv : ∑ i, (v i).natAbs ≤ H) (i : ι) : (v i).natAbs ≤ H :=
  (single_le_sum (f := fun j => (v j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hv

variable [LinearOrder ι]

/-- Recombine the diagonal with its row before applying the triangle
inequality. Both A and A plus its upper-triangular row have the same bound. -/
theorem row_bound (hv : ∑ i, (v i).natAbs ≤ H) (i : ι) :
    (Scales.A v i).natAbs ≤ (v i).natAbs * H ∧
    (Scales.A v i + ∑ j, Scales.B v i j).natAbs ≤ (v i).natAbs * H := by
  let f := fun j => (if i = j then 2*v i ^ 2 else 0) - v i * v j
  have he : Scales.A v i = ∑ j, f j := by
    simp only [f, sum_sub_distrib, Fintype.sum_ite_eq i (fun _ => 2*v i ^ 2),
      ← mul_sum, Scales.A]
  have hterm (j : ι) :
      (f j).natAbs ≤ (v i).natAbs * (v j).natAbs ∧
      (f j + Scales.B v i j).natAbs ≤ (v i).natAbs * (v j).natAbs := by
    by_cases h : i = j
    · subst j
      have hf : f i = v i * v i := by simp [f]; ring
      simp [hf, Scales.B, Int.natAbs_mul]
    · by_cases hl : i < j <;> simp [f, Scales.B, h, hl, Int.natAbs_mul]
  have hsum : (∑ j, (v i).natAbs * (v j).natAbs) ≤ (v i).natAbs * H := by
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ hv
  rw [he, ← sum_add_distrib]
  exact ⟨(Int.natAbs_sum_le _ _).trans ((sum_le_sum (fun j _ => (hterm j).1)).trans hsum),
    (Int.natAbs_sum_le _ _).trans ((sum_le_sum (fun j _ => (hterm j).2)).trans hsum)⟩

theorem A_bound (hv : ∑ i, (v i).natAbs ≤ H) (i : ι) :
    (Scales.A v i).natAbs ≤ H^2 := by
  rw [sq]
  exact (row_bound hv i).1.trans (Nat.mul_le_mul_right _ (coordinate hv i))

theorem B_bound (hv : ∑ i, (v i).natAbs ≤ H) (i j : ι) :
    (Scales.B v i j).natAbs ≤ H^2 := by
  unfold Scales.B
  split
  · rw [Int.natAbs_mul, sq]
    exact Nat.mul_le_mul (coordinate hv i) (coordinate hv j)
  · exact Nat.zero_le _

theorem D_bound (hv : ∑ i, (v i).natAbs ≤ H) :
    (Scales.D v).natAbs ≤ H^2 := by
  rw [Scales.D, ← sum_add_distrib]
  apply (Int.natAbs_sum_le _ _).trans
  apply (sum_le_sum (fun i _ => (row_bound hv i).2)).trans
  rw [← sum_mul, sq]
  exact Nat.mul_le_mul_right _ hv

end Scales

/-! ## Triangular exponents -/

theorem degree_twice_bound (l : ℤ) : 2 * degree l ≤ l.natAbs^2 + l.natAbs := by
  have he : 2*(degree l : ℤ) = l^2-l := by rw [twice_degree]; ring
  have ha := Int.natAbs_sub_le (l^2) l
  rw [← he, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at ha
  exact ha

theorem choose_bound (l : ℤ) : 0 ≤ chooseTwo l ∧ (chooseTwo l).natAbs ≤ l.natAbs^2 := by
  have he : chooseTwo l = (degree l : ℤ) := by
    have h := twice_chooseTwo l
    have h' := twice_degree l
    linarith only [h,h']
  have hl : l.natAbs ≤ l.natAbs^2 := by
    cases l.natAbs with
    | zero => simp
    | succ n => rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  rw [he, Int.natAbs_natCast]
  have := degree_twice_bound l
  omega

theorem span_abs (hl : l ∈ spanIdx K) : l.natAbs ≤ K+1 := by
  rw [spanIdx, mem_Icc] at hl
  omega

theorem span_degree (hl : l ∈ spanIdx K) : 2*degree l ≤ K*(K+1) := by
  rw [spanIdx, mem_Icc] at hl
  have he := mul_nonneg (show 0 ≤ l+K by omega) (show 0 ≤ (K:ℤ)+1-l by omega)
  have h : 2*(degree l:ℤ) ≤ (K:ℤ)*(K+1) := by
    rw [twice_degree]
    linarith only [he]
  exact_mod_cast h


/-! ## The actual four boxes -/

theorem box_cases (hp : p ∈ tripleBox K b m) :
    (m.val < 2 ∧ 0 ≤ p.1 ∧ p.1 ≤ K ∧ p.2.1 ≤ K ∧ p.2.2 < b) ∨
    (2 ≤ m.val ∧ p.1 ∈ spanIdx K ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ K ∧ p.2.2 ≤ K) := by
  rw [tripleBox, mem_product, mem_product, firstInterval, secondInterval, thirdInterval] at hp
  split at hp
  · left
    rw [mem_Icc, mem_range, mem_range] at hp
    omega
  · right
    rw [mem_Icc, mem_range] at hp
    exact ⟨by omega,hp.1,hp.2.1.1,hp.2.1.2,by omega⟩

theorem sign_bound (hp : p ∈ tripleBox K b m) : (signExp m p).natAbs ≤ (K+1)^2 := by
  rcases box_cases hp with ⟨hm,h1,h2,h3,_⟩ | ⟨hm,h1,h2,h3,_⟩
  · rw [signExp, if_pos hm, jIndex]
    have hs : (p.1+p.2.1+m.val : ℤ).natAbs ≤ 2*K+1 := by omega
    exact hs.trans (by nlinarith)
  · rw [signExp, if_neg (not_lt.mpr hm)]
    rw [spanIdx, mem_Icc] at h1
    have hs : (p.1+p.2.1+(if m.val = 2 then 0 else 1) : ℤ).natAbs ≤ 2*K+2 := by
      split <;> omega
    have hK : 1 ≤ K^2 := Nat.one_le_pow _ _ (by omega)
    exact hs.trans (by linarith only [hK])

theorem argument_bound (hb : 1 ≤ b) (hp : p ∈ tripleBox K b m) :
    (argExp b m p).natAbs ≤ 2*b*(K+1) := by
  rcases box_cases hp with ⟨hm,h1,h2,h3,h4⟩ | ⟨hm,h1,_,_,h4⟩
  · rw [argExp, if_pos hm]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have hx : (p.1-p.2.1).natAbs ≤ K := by omega
    apply (Nat.add_le_add (Nat.mul_le_mul_left b hx) h4.le).trans
    nlinarith
  · rw [argExp, if_neg (not_lt.mpr hm)]
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have ht : (if m.val = 2 then (p.2.2:ℤ) else -(p.2.2:ℤ)-1).natAbs ≤ K+1 := by
      split <;> omega
    apply (Nat.add_le_add (Nat.mul_le_mul_left b (span_abs h1))
      (ht.trans (Nat.le_mul_of_pos_left _ hb))).trans
    exact le_of_eq (by ring)

theorem triple_degree (hp : p ∈ tripleBox K b m) : tExp m p ≤ (2*K+1)*(K+1) := by
  rcases box_cases hp with ⟨hm,h1,h2,h3,_⟩ | ⟨hm,h1,_,h3,h4⟩
  · rw [tExp, if_pos hm]
    have hj : (-jIndex m p).natAbs ≤ 2*K+1 := by unfold jIndex; omega
    have hd := (degree_twice_bound (-jIndex m p)).trans
      (Nat.add_le_add (Nat.pow_le_pow_left hj 2) hj)
    linarith only [hd]
  · rw [tExp, if_neg (not_lt.mpr hm)]
    have hd := span_degree h1
    have hn := span_degree (show -(p.2.1:ℤ) ∈ spanIdx K by rw [spanIdx, mem_Icc]; omega)
    have hc := Nat.mul_le_mul h3 h4
    linarith only [hd, hn, hc, Nat.zero_le K]

theorem ordinaryT_sharp (B H : ℕ) (hl : l ∈ spanIdx K) :
    degree l ≤ (1+B*H+K)^2 := by
  have h := Nat.pow_le_pow_left (show K+1 ≤ 1+B*H+K by omega) 2
  have ht : degree l ≤ (K+1)^2 := by linarith only [span_degree hl, Nat.zero_le K, Nat.zero_le (K^2)]
  omega

theorem quotientT_sharp (B H : ℕ) (hp : p ∈ tripleBox K b m) :
    tExp m p ≤ 2*(1+B*H+K)^2 := by
  have h := Nat.pow_le_pow_left (show K+1 ≤ 1+B*H+K by omega) 2
  have ht : tExp m p ≤ 2*(K+1)^2 := by linarith only [triple_degree hp, Nat.zero_le K]
  omega

theorem ordinaryT_bound (B H : ℕ) (hl : l ∈ spanIdx K) :
    degree l ≤ 32*(1+B*H+K)^2 :=
  (ordinaryT_sharp B H hl).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem quotientT_bound (B H : ℕ) (hp : p ∈ tripleBox K b m) :
    tExp m p ≤ 32*(1+B*H+K)^2 :=
  (quotientT_sharp B H hp).trans (Nat.mul_le_mul_right _ (by decide))


/-! ## Unit exponents at each tag -/

/-- Both triangular exponents lie in the same nonnegative interval. -/
theorem choose_diff {x y : ℤ} (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ H) :
    (chooseTwo x - chooseTwo y).natAbs ≤ H^2 := by
  obtain ⟨h1,h2⟩ := choose_bound x
  obtain ⟨h3,h4⟩ := choose_bound y
  have hx' := h2.trans (Nat.pow_le_pow_left hx 2)
  have hy' := h4.trans (Nat.pow_le_pow_left hy 2)
  omega

lemma signed_square (hb : 1 ≤ b) :
    ((b:ℤ)^2-1).natAbs ≤ b^2 ∧ (1-(b:ℤ)^2).natAbs ≤ b^2 := by
  have : 1 ≤ b^2 := Nat.one_le_pow _ _ hb
  rw [← Nat.cast_pow]
  omega

lemma scaled_bound {x y : ℤ} (hx : x.natAbs ≤ B^2) (hy : y.natAbs ≤ H^2) :
    (x*y).natAbs ≤ (1+B*H+K)^2 := by
  rw [Int.natAbs_mul]
  apply (Nat.mul_le_mul hx hy).trans
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

lemma ordinary_cross {x : ℤ} (hx : x.natAbs ≤ H) (hB : 1 ≤ B) (hl : l ∈ spanIdx K) :
    (chooseTwo x + x*l).natAbs ≤ (1+B*H+K)^2 := by
  have hx' := hx.trans (Nat.le_mul_of_pos_left H hB)
  have hc := (choose_bound x).2.trans (Nat.pow_le_pow_left hx' 2)
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul]
  apply (Nat.add_le_add hc (Nat.mul_le_mul hx' (span_abs hl))).trans
  nlinarith [Nat.zero_le (B*H*K)]

lemma quotient_cross {x : ℤ} (hx : x.natAbs ≤ H) (hb : 1 ≤ b)
    (hbB : b ≤ B) (hp : p ∈ tripleBox K b m) :
    (chooseTwo ((b:ℤ)*x) - chooseTwo x + x * argExp b m p).natAbs ≤ (1+B*H+K)^2 := by
  have hx' := hx.trans (Nat.le_mul_of_pos_left H (hb.trans hbB))
  have hy : ((b:ℤ)*x).natAbs ≤ B*H := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul hbB hx
  have hz := (argument_bound hb hp).trans
    (Nat.mul_le_mul_right (K+1) (Nat.mul_le_mul_left 2 hbB))
  apply (Int.natAbs_add_le _ _).trans
  rw [Int.natAbs_mul]
  apply (Nat.add_le_add (choose_diff hy hx') (Nat.mul_le_mul hx hz)).trans
  linarith only [Nat.zero_le ((K+1)^2)]

section Tags

variable [Fintype ι] [LinearOrder ι] {v : ι → ℤ}

theorem ordinaryE_sharp (hB : 1 ≤ B) (hv : ∑ i, (v i).natAbs ≤ H)
    (hl : l ∈ spanIdx K) (r : Tag ι a) :
    (ordinaryE v l r).natAbs ≤ (1+B*H+K)^2 := by
  have hH : H ≤ B*H := Nat.le_mul_of_pos_left _ hB
  have h2 : H^2+1 ≤ (1+B*H+K)^2 := by
    apply le_trans _ (Nat.pow_le_pow_left (show H+1 ≤ 1+B*H+K by omega) 2)
    nlinarith
  rcases r with r | i | i | ⟨i,j⟩ | r <;> simp only [ordinaryE, Sum.elim_inl, Sum.elim_inr]
  · split
    · have ha : l.natAbs ≤ K+1 := span_abs hl
      apply ha.trans
      apply le_trans _ (Nat.pow_le_pow_left (show K+1 ≤ 1+B*H+K by omega) 2)
      nlinarith
    · split
      · exact (Int.natAbs_sub_le _ _).trans
          ((Nat.add_le_add_right (D_bound hv) 1).trans h2)
      · exact Nat.zero_le _
  · exact ordinary_cross (coordinate hv i) hB hl
  · rw [Int.natAbs_neg]
    exact (A_bound hv i).trans (by omega)
  · rw [Int.natAbs_neg]
    exact (B_bound hv i j).trans (by omega)
  · exact Nat.zero_le _

theorem quotientE_sharp (hb : 1 ≤ b) (hbB : b ≤ B) (hv : ∑ i, (v i).natAbs ≤ H)
    (hp : p ∈ tripleBox K b m) (r : Tag ι a) :
    (quotientE v b m p r).natAbs ≤ (1+B*H+K)^2 := by
  have h1 := (signed_square hb).1.trans (Nat.pow_le_pow_left hbB 2)
  have h2 := (signed_square hb).2.trans (Nat.pow_le_pow_left hbB 2)
  rcases r with r | i | i | ⟨i,j⟩ | r <;> simp only [quotientE, Sum.elim_inl, Sum.elim_inr]
  · split
    · exact (sign_bound hp).trans (Nat.pow_le_pow_left (by omega) 2)
    · split
      · exact scaled_bound h1 (D_bound hv)
      · exact Nat.one_le_pow _ _ (by omega)
  · exact quotient_cross (coordinate hv i) hb hbB hp
  · exact scaled_bound h2 (A_bound hv i)
  · exact scaled_bound h2 (B_bound hv i j)
  · exact Nat.zero_le _

/-- A common conservative bound for the base powers and the t-degree. -/
theorem ordinaryE_bound (hB : 1 ≤ B) (hv : ∑ i, (v i).natAbs ≤ H)
    (hl : l ∈ spanIdx K) (r : Tag ι a) :
    (ordinaryE v l r).natAbs ≤ 32*(1+B*H+K)^2 :=
  (ordinaryE_sharp hB hv hl r).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem quotientE_bound (hb : 1 ≤ b) (hbB : b ≤ B) (hv : ∑ i, (v i).natAbs ≤ H)
    (hp : p ∈ tripleBox K b m) (r : Tag ι a) :
    (quotientE v b m p r).natAbs ≤ 32*(1+B*H+K)^2 :=
  (quotientE_sharp hb hbB hv hp r).trans (Nat.le_mul_of_pos_left _ (by decide))

end Tags

#print axioms coordinate
#print axioms row_bound
#print axioms A_bound
#print axioms B_bound
#print axioms D_bound
#print axioms degree_twice_bound
#print axioms choose_bound
#print axioms span_abs
#print axioms span_degree
#print axioms box_cases
#print axioms sign_bound
#print axioms argument_bound
#print axioms triple_degree
#print axioms ordinaryT_sharp
#print axioms quotientT_sharp
#print axioms ordinaryT_bound
#print axioms quotientT_bound
#print axioms choose_diff
#print axioms signed_square
#print axioms scaled_bound
#print axioms ordinary_cross
#print axioms quotient_cross
#print axioms ordinaryE_sharp
#print axioms quotientE_sharp
#print axioms ordinaryE_bound
#print axioms quotientE_bound

end ECIdentity.PowerBudget
