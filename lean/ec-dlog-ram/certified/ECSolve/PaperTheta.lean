import ECSolve.PaperSchedule
import Mathlib.Analysis.SpecificLimits.Normed

/-! Theta coefficients and translated balls. The characteristic-zero
constant-term argument uses only lattice counting, avoiding cusp integrality. -/
namespace ECSolve.ShortBox.Theta
open Finset
variable {m : ℕ} (A : ℕ)

/-- The full coefficient sequence, independent of a truncation. -/
def coeff (z : Label A m) (j : ℕ) := counts A j ℚ z ⟨j,by omega⟩

theorem truncate (H : ℕ) (z : Label A m) (j : Fin (H+1)) :
    counts A H ℚ z j = coeff A z j := by
  unfold coeff counts
  congr 2
  ext u
  simp only [mem_filter,fiber,mem_ball,index,Fin.ext_iff]
  have h : 0 ≤ normSq u := sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hj := j.isLt
  by_cases he : residue A u = z <;> simp [he]; omega

theorem cumulative (H : ℕ) (z : Label A m) :
    ∑ j : Fin (H+1), coeff A z j = ((fiber A H z).card : ℚ) := by
  simp_rw [← truncate A H, counts]
  have h := sum_fiberwise_of_maps_to (s := fiber A H z) (g := index H)
    (fun _ _ => mem_univ _) (fun _ => (1:ℚ))
  simpa using h

def stride (m : ℕ) := (m+1)*(A^2+1)
def radius (m n : ℕ) := (n*stride A m)^2
def volume (z : Label A m) (n : ℕ) := (fiber A (radius A m n) z).card

def move (b : Label A m) (u : Pair m) : Pair m :=
  (fun i => u.1 i + ((b i).val:ℤ),u.2)

theorem move_residue (b : Label A m) (u : Pair m) :
    residue A (move A b u) = residue A u + b := by
  funext i
  simp [residue,move,label,add_right_comm]

theorem move_norm (b : Label A m) (u : Pair m) (n : ℕ)
    (h : normSq u ≤ radius A m n) :
    normSq (move A b u) ≤ radius A m (n+1) := by
  let R : ℤ := (n:ℤ)*stride A m
  let B : ℤ := (A:ℤ)^2+1
  have hr : 0 ≤ R := by unfold R; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have hh : normSq u ≤ R^2 := by simpa [radius,R] using h
  have hi (i : Fin m) : (u.1 i)^2 ≤ R^2 := by
    refine le_trans (le_add_of_nonneg_right (sq_nonneg (u.2 i))) ?_
    exact (single_le_sum (f := fun j => (u.1 j)^2+(u.2 j)^2)
      (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)).trans hh
  have hu : normSq (move A b u) ≤ normSq u + ∑ _ : Fin m, (2*R*B+B^2) := by
    unfold normSq
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hx : u.1 i ≤ R := by nlinarith [hi i]
    have he : ((b i).val:ℤ) ≤ B := by unfold B; exact_mod_cast (b i).val_lt.le
    dsimp [move]
    nlinarith [mul_le_mul_of_nonneg_right hx (Int.natCast_nonneg (b i).val),
      mul_le_mul_of_nonneg_left he hr, pow_le_pow_left₀ (Int.natCast_nonneg _) he 2]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  have he : (radius A m (n+1):ℤ) = (R + (m+1:ℤ)*B)^2 := by
    simp [radius,R,stride,B]
    ring
  rw [he]
  have h₁ : 0 ≤ R*B := mul_nonneg hr hb
  have h₂ : 0 ≤ ((m:ℤ)^2+m+1)*B^2 := by positivity
  linarith

theorem translate_le (z w : Label A m) (n : ℕ) :
    volume A z n ≤ volume A w (n+1) := by
  apply card_le_card_of_injOn (move A (w-z))
  · intro u hu
    obtain ⟨hh,hz⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(mem_ball _ _).mpr
      (move_norm A _ u n ((mem_ball _ _).mp hh)),by rw [move_residue,hz,add_sub_cancel]⟩
  · intro u _ v _ h
    exact Prod.ext (funext fun i => add_right_cancel (congrFun (congrArg Prod.fst h) i))
      (show (move A (w-z) u).2 = (move A (w-z) v).2 from congrArg Prod.snd h)

theorem poly (z : Label A m) (n : ℕ) (hn : 1 ≤ n) :
    volume A z (2*n) ≤ (8*stride A m^2+1)^(2*m)*n^(4*m) := by
  let H := radius A m (2*n)
  have hc : volume A z (2*n) ≤ ((2*H+1)^m)*((2*H+1)^m) := by
    unfold volume fiber ball
    refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
    simp only [card_product,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
      Int.card_Icc]
    have he : ((H:ℤ)+1 - -(H:ℤ)).toNat = 2*H+1 := by omega
    unfold H at he ⊢
    rw [he]
  have he : 2*H+1 ≤ (8*stride A m^2+1)*n^2 := by
    unfold H radius
    nlinarith [Nat.one_le_pow 2 n hn]
  refine hc.trans ?_
  rw [← pow_add, ← two_mul]
  refine (Nat.pow_le_pow_left he _).trans_eq ?_
  rw [mul_pow,← pow_mul,show 2*(2*m) = 4*m by omega]

theorem origin : 1 ≤ volume A (0 : Label A m) 0 := by
  apply card_pos.mpr
  refine ⟨(0,0),mem_filter.mpr ⟨(mem_ball _ _).mpr ?_,?_⟩⟩
  · simp [normSq]
  · ext i
    simp [residue,label]

open Filter
theorem slow (r : ℝ) (hr : 1 < r) :
    ∃ n, (volume A (0 : Label A m) (2*n+2):ℝ) <
      r * volume A (0 : Label A m) (2*n) := by
  by_contra! h
  have lower (n : ℕ) : r^n ≤ (volume A (0 : Label A m) (2*n):ℝ) := by
    induction n with
    | zero => simpa using (show (1:ℝ) ≤ volume A (0 : Label A m) 0 by exact_mod_cast origin A)
    | succ n ih =>
      rw [pow_succ',Nat.mul_succ]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (h n)
  let C : ℝ := (8*(stride A m:ℝ)^2+1)^(2*m)
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt (4*m) hr).const_mul C
  rw [mul_zero] at ht
  obtain ⟨n,hn,hh⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  change C * ((n:ℝ)^(4*m)/r^n) < 1 at hh
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos (by linarith : 0 < r) n),one_mul] at hh
  apply (lower n).not_gt
  refine lt_of_le_of_lt ?_ hh
  unfold C
  exact_mod_cast poly A (0 : Label A m) n hn


theorem full_relation (b : Label A m → ℚ)
    (h : ∀ j : ℕ, ∑ z, coeff A z j * b z = 0) : ∑ z, b z = 0 := by
  have hv (n : ℕ) : ∑ z, (volume A z n:ℚ)*b z = 0 := by
    unfold volume
    simp_rw [← cumulative, sum_mul]
    rw [sum_comm]
    exact sum_eq_zero fun j _ => h j
  let f := fun z => (b z : ℝ)
  suffices hzero : ∑ z, f z = 0 by
    unfold f at hzero
    exact_mod_cast hzero
  by_contra hn
  let S := |∑ z, f z|
  let T := ∑ z, |f z|
  have hs : 0 < S := abs_pos.mpr hn
  have ht : 0 < T := hs.trans_le (abs_sum_le_sum_abs _ _)
  obtain ⟨n,hsl⟩ := slow A (m := m) (1+S/T) (by linarith [div_pos hs ht])
  let L : ℝ := volume A (0 : Label A m) (2*n)
  let U : ℝ := volume A (0 : Label A m) (2*n+2)
  let V := fun z : Label A m => (volume A z (2*n+1):ℝ)
  have hz : ∑ z, V z * f z = 0 := by
    unfold V f
    exact_mod_cast hv (2*n+1)
  have he : L*S ≤ (U-L)*T := by
    calc
      _ = |∑ z, (L-V z)*f z| := by
        simp_rw [sub_mul]
        rw [sum_sub_distrib,hz,sub_zero,← mul_sum,abs_mul,abs_of_nonneg
          (show 0 ≤ L by unfold L; positivity)]
      _ ≤ ∑ z, |(L-V z)*f z| := abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        unfold T
        rw [mul_sum]
        refine sum_le_sum fun z _ => ?_
        have hl : L ≤ V z := by unfold L V; exact_mod_cast translate_le A 0 z (2*n)
        have hu : V z ≤ U := by unfold V U; exact_mod_cast translate_le A z 0 (2*n+1)
        rw [abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl)]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  change U < (1+S/T)*L at hsl
  have hh : U-L < L*S/T := by rw [mul_div_assoc]; linarith
  exact he.not_gt ((lt_div_iff₀ ht).mp hh)

/-- Only the finite vanishing bound remains in characteristic zero. -/
def Vanishing (m H : ℕ) : Prop :=
  ∀ b : Label A m → ℚ, (∀ j ≤ H, ∑ z, coeff A z j * b z = 0) →
    ∀ j : ℕ, ∑ z, coeff A z j * b z = 0

theorem relations_of_vanishing (H : ℕ) (h : Vanishing A m H) : Relations A H ℚ m := by
  intro b hb
  apply full_relation A b
  apply h b
  intro j hj
  have he := hb ⟨j,by omega⟩
  simp_rw [truncate] at he
  exact he

end ECSolve.ShortBox.Theta
