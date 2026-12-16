import ECSolve.PaperQuotientSplitNewtonGrid

/-! The outer exponent on the entire Newton grid. In cone cells only
the mixed product uses the long coordinate, whose depth is complementary
to the short coordinate's depth. No nonzero multiplier premise is needed. -/
noncomputable section
namespace ECSolve.FineDigits.Signed.Compress
open ECIdentity Primary ShortBox Teich Lifted Grid Finset Uniqueness Newton.Formula Digits Scales
attribute [local instance] Pullback.colOrder
variable {A g m D Y d n a : ℕ}

def outerFactor (A m D : ℕ) :=
  10*m*((radius A m D).sqrt + carry A (cutoff A m))^2

private theorem choose_le {x : ℤ} {K : ℕ} (h : x.natAbs^2 ≤ K) :
    chooseTwo x ≤ (K:ℤ) := by
  have := (PowerBudget.choose_bound x).2.trans h
  omega

private theorem energy_le {x y : ℤ} {K : ℕ}
    (hx : x.natAbs^2 ≤ K) (hxy : (x*y).natAbs ≤ K) :
    Signed.energy x y ≤ 2*(K:ℤ) := by
  have hm := choose_le (x := -x) (K := K) (by simpa)
  rw [chooseTwo,show -x * (-x-1) = x*(x+1) by ring] at hm
  unfold Signed.energy
  omega

private theorem count_le {h k : ℕ} (q : Fin k → Choice g)
    (L : Layout (Slots h q) (Fin k) m) : h+3*k ≤ 2*m := by
  have := Fintype.card_congr L
  simp only [Slots,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at this
  omega

private theorem total_le {h k N : ℕ} (q : Fin k → Choice g)
    (L : Layout (Slots h q) (Fin k) m) (e : Axis m (2*g) → Fin N)
    (p : Grid.Point m (2*g)) (x : Fin N → ℤ) (hx : ∀ i, x (e i) = flat (high p) i)
    (hA : 0 < A) (hp : p ∈ points q L A D) :
    (totalDegree (gridOrd q L A e (parity p)) (gridPiece q L A e (parity p)) x).toNat ≤
      (h+3*k) * (((A^2+1)^g)^2 * ((radius A m D).sqrt + carry A (cutoff A m))^2) := by
  let K := ((A^2+1)^g)^2 * ((radius A m D).sqrt + carry A (cutoff A m))^2
  let u := output A (levels L q) p
  have cross (i j : Fin m) (he : levels L q i + levels L q j ≤ 2*g) :
      (u i * u j).natAbs ≤ K :=
    Free.cross_bound hp (levels_le L q) hA i j he
  have square (i : Fin m) (he : levels L q i ≤ g) : (u i).natAbs^2 ≤ K := by
    rw [sq,← Int.natAbs_mul]
    exact cross i i (by omega)
  have short (i : Slots h q) : (u (L (.inl i))).natAbs^2 ≤ K :=
    square _ (by simp [levels])
  obtain ⟨ho,hq⟩ := grid_eval q L A e p x hx
  apply Int.toNat_le.mpr
  unfold totalDegree
  apply le_trans (b := (∑ _ : Fin h, (K:ℤ)) + ∑ _ : Fin k, 3*(K:ℤ))
  · apply add_le_add
    · refine sum_le_sum fun i _ => ?_
      rw [ho i]
      exact choose_le (short (.inl i))
    refine sum_le_sum fun j _ => ?_
    obtain ⟨hc,hn,hy,hl⟩ := hq j
    let i := L (.inr (j,false))
    let l := L (.inr (j,true))
    have hi : (u i).natAbs^2 ≤ K := by
      apply square
      cases he : q j <;> simp [i,levels,he,depth]; omega
    rw [((gridPiece q L A e (parity p) j).evals 0 x).2.2,hc,hn,hy,hl]
    by_cases hj : (q j).isSome
    · rw [ite_eq_left hj,dite_eq_left hj]
      have hpair := cross i l (by
        cases he : q j <;> simp [he] at hj; simp [i,l,levels,depth,he]; omega)
      exact (add_le_add (choose_le (short (.inr ⟨j,hj⟩))) (energy_le hi hpair)).trans
        (by omega)
    · rw [ite_eq_right hj,dite_eq_right hj]
      have hh : (halfIndex (u i)).natAbs ≤ (u i).natAbs := by unfold halfIndex; omega
      exact (choose_le ((Nat.pow_le_pow_left hh 2).trans hi)).trans (by omega)
  · change _ ≤ (↑((h+3*k)*K):ℤ)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)

variable (w : Word Y d) (j : Edge.Step w) (v : Pullback.Forms n a)
    (r : Fin (Edge.quotientCount w j.val) → Choice g)
    (L : Layout (Slots (Edge.ordinaryCount w j.val) r) (Fin (Edge.quotientCount w j.val)) m)

theorem outer_degree (hb : 2 < n) (z : Word n a) (p : Grid.Point m (2*g))
    (s : ℕ) (hs : s ≤ 5) (hA : 0 < A) (hp : p ∈ points r L A D) :
    s * ((gridVector w j v r L A hb (residue p) none).value (assignment z p)).toNat ≤
      ((A^2+1)^g)^2 * outerFactor A m D := by
  rw [gridVector,offset_eq,explicit,Newton.Formula.value,all_degree_eq]
  apply (Nat.mul_le_mul hs
    (total_le r L (gridLabels a m (2*g)) p _ (assignment_grid z p) hA hp)).trans
  apply (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right _ (count_le r L))).trans
  unfold outerFactor
  exact le_of_eq (by ring)

end ECSolve.FineDigits.Signed.Compress
