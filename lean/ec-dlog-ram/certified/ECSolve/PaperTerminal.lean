import ECSolve.PaperSchedule
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Algebra.Order.Field.Rat

/-! Terminal branch counts via a geometric generating function. -/
namespace ECSolve.ShortBox
open Finset ECIdentity.ShortWindow

private theorem series (D : ℤ) (r : ℚ) (hr : 0 ≤ r) (hs : r < 1) :
    ∑ y ∈ Icc 0 D, r^y.toNat ≤ 1/(1-r) := by
  have eq : (∑ y ∈ Icc 0 D, r^y.toNat) = ∑ i ∈ range (D+1).toNat, r^i := by
    apply sum_bij' (fun y _ => y.toNat) (fun (i : ℕ) _ => (i:ℤ))
    all_goals simp only [mem_Icc, mem_range, Int.toNat_natCast]
    all_goals intros; try omega
    all_goals trivial
  rw [eq, le_div_iff₀ (by linarith : 0 < 1-r)]
  linarith [geom_sum_mul r (D+1).toNat, pow_nonneg hr (D+1).toNat]

private theorem mass (W : ℕ) (hw : 0 < W) (r : ℚ) (hr : 0 ≤ r)
    (he : r = 1 - 1/(2*W:ℚ)) : 1/2 ≤ r^W := by
  have h (k : ℕ) : 1 - (k:ℚ)*(1-r) ≤ r^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih hr, mul_nonneg (Nat.cast_nonneg (α := ℚ) k)
        (sq_nonneg (1-r))]
  refine le_trans (le_of_eq ?_) (h W)
  rw [he]
  field_simp
  ring

theorem terminal_count (m W : ℕ) (hw : 0 < W) {D : ℤ} (hd : D ≤ (m:ℤ)*W^2) :
    (terminalPoints (Fin m) D).card ≤ (4*W)^m := by
  let r : ℚ := 1 - 1/(2*W:ℚ)
  have hr : 0 ≤ r := by
    have h : (1:ℚ) ≤ W := by exact_mod_cast hw
    unfold r
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    linarith
  have hs : r < 1 := sub_lt_self _ (by positivity)
  let T := terminalPoints (Fin m) D
  have low (Y : Vec m) (hy : Y ∈ T) : (1/2:ℚ)^m ≤ ∏ i, r^(Y i).toNat := by
    obtain ⟨hp,hq⟩ := mem_terminal.mp hy
    have h : ∑ i, (Y i).toNat ≤ W*m := by
      have hh := sum_le_sum (s := (univ : Finset (Fin m)))
        (f := fun i => 2*(W:ℤ)*((Y i).toNat:ℤ)) (g := fun i => (Y i)^2+(W:ℤ)^2)
        (fun i _ => by rw [Int.toNat_of_nonneg (hp i)]; nlinarith [sq_nonneg (Y i - W)])
      rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
      have hle : ∑ i, ((Y i).toNat:ℤ) ≤ (W:ℤ)*m := by
        apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ) < 2*W)
        linarith
      exact_mod_cast hle
    rw [prod_pow_eq_pow_sum]
    exact (pow_le_pow_left₀ (by norm_num) (mass W hw r hr rfl) m).trans
      (by rw [← pow_mul]; exact pow_le_pow_of_le_one hr hs.le h)
  have hi : (T.card:ℚ)*(1/2:ℚ)^m ≤ (2*(W:ℚ))^m := by
    calc
      _ = ∑ _ ∈ T, (1/2:ℚ)^m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ Y ∈ T, ∏ i, r^(Y i).toNat := sum_le_sum low
      _ ≤ ∑ Y ∈ Fintype.piFinset (fun _ : Fin m => Icc (0:ℤ) D),
          ∏ i, r^(Y i).toNat := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => prod_nonneg fun _ _ => pow_nonneg hr _
      _ = (∑ y ∈ Icc 0 D, r^y.toNat)^m := by
        rw [← prod_univ_sum (fun _ : Fin m => Icc (0:ℤ) D) (fun _ y => r^y.toNat)]
        simp
      _ ≤ _ := by
        apply pow_le_pow_left₀ (sum_nonneg fun _ _ => pow_nonneg hr _)
        refine (series D r hr hs).trans_eq ?_
        unfold r
        field_simp
        ring
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← mul_pow] at hi
  rw [show 2*(W:ℚ)*2 = 4*W by ring] at hi
  exact_mod_cast hi

variable {K : Type} [Field K] {m : ℕ}

/-- Number of formal signed branches, before removing zero terms.
The shell variables remain inside the sums and are not branch indices. -/
def paths {W : ℤ} : Plan K m W → ℕ
  | .stop w => (terminalPoints (Fin m) ((m:ℤ)*w^2)).card
  | .step _ t => ∑ I ∈ (univ : Finset (Fin m)).powerset, I.powerset.card * paths t

theorem paths_le {W : ℤ} (p : Plan K m W) (hl : 1 ≤ terminalWidth p)
    (hu : terminalWidth p ≤ width 33) :
    paths p ≤ (3^m)^depth p * (4*2^33)^m := by
  induction p with
  | stop w =>
    change 1 ≤ w at hl
    change w ≤ (2:ℤ)^33 at hu
    simp only [paths, depth, pow_zero, one_mul]
    apply terminal_count m (2^33) (by positivity)
    push_cast
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  | step l t ih =>
    rw [paths, ← sum_mul, branch_count, card_univ, Fintype.card_fin, depth,
      pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ (ih hl hu)

theorem scheduled_box (law : ShellLaw K m) (e : ℕ) :
    ∃ p : Plan K m (2 * width e),
      fromShells p ∧
      2^m * paths p ≤ 2^(m*(36+4*Nat.clog 2 (e+1))) ∧
      ∀ a b X : Vec m, (∀ i, a i ≤ b i) → (∀ i, |a i| ≤ width e) →
        (∀ i, |b i| ≤ width e) → (∑ i, (X i)^2) ≤ (m:ℤ)*width e^2 →
          box p a b X = ∏ i, if a i ≤ X i ∧ X i < b i then (1:K) else 0 := by
  let k := Nat.clog 2 (e+1)
  have h := schedule law k (e+1) (by omega)
    ((Nat.le_pow_clog (by decide : 1 < 2) (e+1)).trans (Nat.le_add_left _ _))
  rw [show width (e+1) = 2 * width e by unfold width; rw [pow_succ']] at h
  obtain ⟨p,hp,hd,hl,hu⟩ := h
  refine ⟨p,hp,?_,box_correct p⟩
  have ht := paths_le p hl hu
  rw [hd] at ht
  refine (Nat.mul_le_mul_left (2^m) ht).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) m) (2*k)))).trans_eq ?_
  rw [show 4*2^33 = 2^35 by decide]
  simp only [← pow_mul, ← pow_add]
  congr 1
  unfold k
  ring

end ECSolve.ShortBox
