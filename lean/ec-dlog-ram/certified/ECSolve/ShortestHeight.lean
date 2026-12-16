import ECSolve.ShortestTraversal
import ECSolve.ShortestCenter
import ECSolve.IntegralPack

/-!
# Width of reachable prefixes

A partial assignment need not extend to a complete lattice point. For every
feasible edge, its deviation from the current center is bounded by the initial
energy and an inverse diagonal entry. The center sums at most two nested
rows. Thus the bit length of each coefficient increases by an additive
amount at each depth, even at nodes with no feasible extension.
-/

namespace ECSolve.Shortest

open DLog DLog.RationalCenters
open DLog.ExactBall (rationalInterval mem_rationalInterval rationalState rationalVisits)
open DLog.RationalGeometry (QMat)
open ECSolve.TraceCRT.BinaryPT ECSolve.Integral

variable {n : ℕ}

def dataWidth (G : QMat n) : ℕ :=
  max (encode G).width (encode (rows G)).width

def stepBits (n H : ℕ) : ℕ := n + (H + (n + H)) + 1

private theorem abs_rat_le {q : ℚ} {H : ℕ} (hq : (encode q).width ≤ H) :
    |q| ≤ (2 : ℚ)^H := by
  have h : |q.num| ≤ (2 : ℤ)^H := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast ((RatBound.of_width q).mono hq).num
  have h' : |(q.num : ℚ)| ≤ (2 : ℚ)^H := by exact_mod_cast h
  have hden : |(q.den : ℚ)| = q.den := abs_of_nonneg (Nat.cast_nonneg q.den)
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  calc
    |q| = |(q.num : ℚ) / q.den| := congrArg abs (Rat.num_div_den q).symm
    _ = |(q.num : ℚ)| / q.den := by rw [abs_div, hden]
    _ ≤ |(q.num : ℚ)| := div_le_self (abs_nonneg _) hd
    _ ≤ _ := h'

private theorem abs_entry (G : QMat n) (x y : Fin n) :
    |G x y| ≤ (2 : ℚ)^dataWidth G :=
  abs_rat_le ((fin_matrix_entry_width G x y).trans (le_max_left _ _))

private theorem abs_row (G : QMat n) (k : Fin n) (x : Fin (k.val+1)) :
    |lastRow G k x| ≤ (2 : ℚ)^dataWidth G := by
  apply abs_rat_le
  have hm : List.ofFn (lastRow G k) ∈ rows G := List.mem_ofFn.mpr ⟨k,rfl⟩
  have hx : lastRow G k x ∈ List.ofFn (lastRow G k) := List.mem_ofFn.mpr ⟨x,rfl⟩
  exact (width_encode_of_mem hx).trans ((width_encode_of_mem hm).trans (le_max_right _ _))

private theorem inv_le (G : QMat n) {q : ℚ} (hq : q ∈ blockSq G) :
    q⁻¹ ≤ (2 : ℚ)^dataWidth G := by
  rw [squares_eq, List.mem_reverse, List.mem_ofFn] at hq
  obtain ⟨k,rfl⟩ := hq
  rw [squared, inv_inv]
  exact (le_abs_self _).trans (abs_row _ _ _)

private theorem sum_le {ι : Type} (s : Finset ι) (u : ι → ℚ) {K : ℕ}
    (hs : s.card ≤ n) (hu : ∀ j ∈ s, |u j| ≤ (2 : ℚ)^K) :
    |∑ j ∈ s, u j| ≤ (2 : ℚ)^(n+K) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_card_nsmul s _ _ hu).trans
  rw [nsmul_eq_mul, pow_add]
  have h : s.card ≤ (2 : ℕ)^n := hs.trans Nat.lt_two_pow_self.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem shift_le (G : QMat n) (k : Fin n) (i : Fin (k.val+1)) (z : List ℤ)
    (hl : z.length ≤ n) {K : ℕ} (hz : ∀ a ∈ z, |(a : ℚ)| ≤ (2 : ℚ)^K) :
    |shift G k i z| ≤ (2 : ℚ)^(n+(dataWidth G+K)) := by
  refine sum_le _ _ (by rw [Finset.card_range]; exact hl) ?_
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hc : |column G (i.castLE k.isLt) (k.val + 1 + j)| ≤ (2 : ℚ)^dataWidth G := by
    unfold column
    split
    · exact abs_entry _ _ _
    · rw [abs_zero]; positivity
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
    abs_mul, pow_add]
  exact mul_le_mul hc (hz _ (List.getElem_mem hj')) (abs_nonneg _) (by positivity)

private theorem center_le (G : QMat n) (z : List ℤ) (hl : z.length < n) {K : ℕ}
    (hz : ∀ a ∈ z, |(a : ℚ)| ≤ (2 : ℚ)^K) :
    |center G z| ≤ (2 : ℚ)^(n+(dataWidth G+(n+(dataWidth G+K)))) := by
  let k : Fin n := ⟨n - (z.length+1), by omega⟩
  have he : k.val + 1 + z.length = n := by dsimp [k]; omega
  rw [center_eq G z k he, abs_neg]
  refine sum_le _ _ (by rw [Finset.card_univ, Fintype.card_fin]; exact k.isLt) ?_
  intro i _
  rw [abs_mul, pow_add]
  exact mul_le_mul (abs_row G k i) (shift_le _ _ _ _ hl.le hz) (abs_nonneg _) (by positivity)

private theorem distance_le (G : QMat n) {q E x : ℚ} {a : ℤ} (hq : q ∈ blockSq G)
    (hp : 0 < q) (hE : E ≤ (2 : ℚ)^dataWidth G) (ha : a ∈ rationalInterval x q E) :
    |(a : ℚ) - x| ≤ (2 : ℚ)^dataWidth G := by
  have h := (mem_rationalInterval x hp E a).mp ha
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    ((a : ℚ)-x)^2 ≤ (2 : ℚ)^dataWidth G / q := by
      rw [le_div_iff₀ hp, mul_comm]
      exact h.trans hE
    _ ≤ ((2 : ℚ)^dataWidth G)^2 := by
      rw [div_eq_mul_inv, sq]
      exact mul_le_mul_of_nonneg_left (inv_le G hq) (by positivity)

theorem prefix_bound {G : QMat n} (hg : GramMatrix.Valid G) {B : ℚ}
    (hB : B ≤ (2 : ℚ)^dataWidth G) {j : ℕ} (hj : j ≤ (blockSq G).length)
    {z : List ℤ} (hz : z ∈ level (center G) (blockSq G) B j) :
    (rationalState (center G) (blockSq G) B z).2 ≤ B ∧
      ∀ a ∈ z, |(a : ℚ)| ≤ (2 : ℚ)^(j * stepBits n (dataWidth G)) := by
  induction j generalizing z with
  | zero =>
    rw [level, List.mem_singleton] at hz
    simp [hz, rationalState]
  | succ j ih =>
    rw [level, List.mem_flatMap] at hz
    obtain ⟨w,hw,hm⟩ := hz
    obtain ⟨he,hc⟩ := ih (by omega) hw
    have hl : w.length < (blockSq G).length := (level_length _ _ _ hw).trans_lt hj
    have hln : w.length < n := by simpa only [squares_length] using hl
    obtain ⟨a,rfl,ha⟩ := mem_child _ _ _ hl hm
    have hq := List.getElem_mem hl
    have hp := squares_pos hg _ hq
    have hd := distance_le G hq hp (he.trans hB) ha
    constructor
    · rw [rationalState, state_cons _ _ _ hl]
      exact (sub_le_self _ (mul_nonneg hp.le (sq_nonneg _))).trans he
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · let K := n+(dataWidth G+(n+(dataWidth G+j*stepBits n (dataWidth G))))
      have hK : dataWidth G ≤ K := by dsimp [K]; omega
      have hs : (j+1)*stepBits n (dataWidth G) = K+1 := by
        rw [Nat.succ_mul]
        dsimp only [K, stepBits]
        omega
      calc
        |(x : ℚ)| = |((x : ℚ) - center G w) + center G w| := by rw [sub_add_cancel]
        _ ≤ |(x : ℚ) - center G w| + |center G w| := abs_add_le _ _
        _ ≤ (2 : ℚ)^K + 2^K := add_le_add
          (hd.trans (pow_le_pow_right₀ (by norm_num) hK)) (center_le G w hln hc)
        _ = _ := by rw [hs, pow_succ, mul_two]
    · exact (hc x hx).trans (pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_right _ (Nat.le_succ _)))

/-- The cumulative count and the entire ordered frontier fit a common bound. -/
theorem frontier_width {G : QMat n} (hg : GramMatrix.Valid G) {B : ℚ}
    (hB : B ≤ (2 : ℚ)^dataWidth G) {j : ℕ} (hj : j ≤ (blockSq G).length) :
    let N := rationalVisits (center G) (blockSq G) B
    let V := vectorWidth n (n * stepBits n (dataWidth G) + 5)
    (encode (level (center G) (blockSq G) B j, spent (center G) (blockSq G) B j)).width ≤
      vectorWidth N V + (N + 1) + 1 := by
  have hl := level_bound (center G) (blockSq G) B hj
  have hjn : j ≤ n := by simpa only [squares_length] using hj
  rw [width_encode_prod, width_encode_nat]
  refine Nat.succ_le_succ (Nat.add_le_add ?_ ?_)
  · have hv (z) (hz : z ∈ level (center G) (blockSq G) B j) :
        (encode z).width ≤ vectorWidth n (n * stepBits n (dataWidth G) + 5) := by
      have hz' : z.length ≤ n := (level_length _ _ _ hz).trans_le hjn
      refine (width_encode_list_le z (w := n * stepBits n (dataWidth G) + 5) ?_).trans
        (Nat.succ_le_succ (Nat.mul_le_mul_right _ hz'))
      intro a ha
      have hw := (prefix_bound hg hB hj hz).2 a ha
      have hx := hw.trans (pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_right (stepBits n (dataWidth G)) hjn))
      exact width_int_of_bound (by exact_mod_cast hx)
    exact (width_encode_list_le _ hv).trans (Nat.succ_le_succ
      (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans hl)))
  · exact Nat.succ_le_succ ((Nat.size_le.mpr Nat.lt_two_pow_self).trans
      ((Nat.le_add_right _ _).trans hl))

theorem budget_bound (G : QMat (n+1)) :
    GramShortest.normSq G (GramShortest.first (n+1)) ≤ (2 : ℚ)^dataWidth G := by
  rw [GramShortest.normSq_first]
  exact (le_abs_self _).trans (abs_entry _ _ _)

end ECSolve.Shortest
