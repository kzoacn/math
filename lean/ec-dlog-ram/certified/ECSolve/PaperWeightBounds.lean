import ECSolve.PaperCompressed
import ECSolve.PaperFiniteDecode
import Mathlib.LinearAlgebra.Matrix.Rank

namespace ECSolve.ShortBox.WeightBounds
open Matrix Finset ECSolve.ShortBox.Theta
variable {I : Type} [Fintype I] [DecidableEq I] {N B : ℕ}

theorem det_bound (M : Matrix I I ℤ) (h : ∀ i j, (M i j).natAbs ≤ B)
    (hn : Fintype.card I ≤ N) (hp : 0 < N * B) :
    M.det.natAbs ≤ (N * B)^N := by
  rw [det_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm I, B ^ Fintype.card I := by
      refine sum_le_sum fun σ _ => ?_
      rw [Units.smul_def,zsmul_eq_mul,Int.cast_id,Int.natAbs_mul,Int.units_natAbs,one_mul,Int.natAbs_prod]
      simpa using (prod_le_prod (s := univ) fun i _ => h (σ i) i)
    _ = (Fintype.card I).factorial * B ^ Fintype.card I := by
      simp [Fintype.card_perm]
    _ ≤ N ^ Fintype.card I * B ^ Fintype.card I :=
      Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hn _))
    _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_right hp hn

theorem gram_ne (M : Matrix (Fin N) I ℤ)
    (h : LinearIndependent ℚ (M.map (Int.cast : ℤ → ℚ)).col) :
    (Mᵀ * M).det ≠ 0 := by
  let T := M.map (Int.cast : ℤ → ℚ)
  have hk : LinearMap.ker (Tᵀ * T).mulVecLin = ⊥ := by
    rw [ker_mulVecLin_transpose_mul_self]
    exact LinearMap.ker_eq_bot.mpr (mulVec_injective_iff.mpr h)
  have hu : IsUnit (Tᵀ * T) := mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hk)
  have he : ((Mᵀ * M).det : ℚ) ≠ 0 := by
    rw [Int.cast_det,map_mul_intCast]
    exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero
  exact fun e => he (by rw [e,Int.cast_zero])

def bound (N B : ℕ) := N * B * (N * (N * (B * B))) ^ N

theorem solve (M : Matrix (Fin N) I ℤ) (h : ∀ i j, (M i j).natAbs ≤ B)
    (hn : Fintype.card I ≤ N) (hp : 0 < N) (hb : 0 < B)
    (hi : LinearIndependent ℚ (M.map (Int.cast : ℤ → ℚ)).col) :
    ∃ d : ℤ, d ≠ 0 ∧ d.natAbs ≤ bound N B ∧ ∃ w : Fin N → ℤ,
      (∀ j, (w j).natAbs ≤ bound N B) ∧ ∀ i, (∑ j, w j * M j i) = d := by
  let G := Mᵀ * M
  let y := G.cramer (fun _ => 1)
  let C := N * (B * B)
  have hc : 0 < C := by unfold C; positivity
  have hg (i j) : (G i j).natAbs ≤ C := by
    unfold G
    rw [Matrix.mul_apply]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin N, B * B := sum_le_sum fun k _ => by
        rw [Int.natAbs_mul,transpose_apply]
        exact Nat.mul_le_mul (h k i) (h k j)
      _ = C := by simp [C]
  have hy (i) : (y i).natAbs ≤ (N * C)^N := by
    unfold y
    rw [cramer_apply]
    apply det_bound _ _ hn (by positivity)
    intro j k
    rw [updateCol_apply]
    split
    · exact hc
    · exact hg _ _
  refine ⟨G.det,gram_ne M hi,(det_bound G hg hn (by positivity)).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < N * B)),M *ᵥ y,?_,?_⟩
  · intro j
    change (∑ i, M j i * y i).natAbs ≤ _
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : I, B * (N * C)^N := sum_le_sum fun i _ => by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (h _ _) (hy _)
      _ ≤ bound N B := by
        simp only [sum_const,card_univ,smul_eq_mul,bound,mul_assoc]
        exact Nat.mul_le_mul_right _ hn
  · intro i
    have e : Mᵀ *ᵥ M *ᵥ y = G.det • (fun _ : I => (1:ℤ)) := by
      rw [mulVec_mulVec]
      exact mulVec_cramer G _
    simpa [mulVec,dotProduct,mul_comm] using congrFun e i

theorem simultaneous {Z : Type} [Finite Z] (a : Z → Fin N → ℤ)
    (ha : ∀ z j, (a z j).natAbs ≤ B) (hp : 0 < N) (hb : 0 < B)
    (c : Fin N → ℚ) (hc : ∀ z, ∑ j, c j * (a z j : ℚ) = 1) :
    ∃ d : ℤ, d ≠ 0 ∧ d.natAbs ≤ bound N B ∧ ∃ w : Fin N → ℤ,
      (∀ j, (w j).natAbs ≤ bound N B) ∧ ∀ z, (∑ j, w j * a z j) = d := by
  classical
  let f : Z → Fin N → ℚ := fun z j => a z j
  obtain ⟨s,hs,hspan,hi⟩ := exists_linearIndependent ℚ (Set.range f)
  let _ := ((Set.finite_range f).subset hs).fintype
  choose g hg using fun i : s => show ∃ z, f z = i.val from hs i.property
  let M : Matrix (Fin N) s ℤ := Matrix.of fun j i => a (g i) j
  have he : (M.map (Int.cast : ℤ → ℚ)).col = (Subtype.val : s → Fin N → ℚ) :=
    funext fun i => hg i
  have hn : Fintype.card s ≤ N := by simpa using hi.fintype_card_le_finrank
  obtain ⟨d,hd,hd',w,hw,hw'⟩ :=
    solve M (fun i j => ha _ _) hn hp hb (by rw [he]; exact hi)
  refine ⟨d,hd,hd',w,hw,fun z => ?_⟩
  let v : Fin N → ℚ := fun j => w j
  have haux (x : Fin N → ℚ) (hx : x ∈ Submodule.span ℚ s) :
      v ⬝ᵥ x = (d:ℚ) * (c ⬝ᵥ x) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      let i : s := ⟨x,hx⟩
      change v ⬝ᵥ i.val = (d:ℚ) * (c ⬝ᵥ i.val)
      rw [← hg i]
      change (∑ j, (w j:ℚ) * (a (g i) j:ℚ)) = (d:ℚ) * (∑ j, c j * (a (g i) j:ℚ))
      rw [hc,mul_one]
      exact_mod_cast (show ∑ j, w j * a (g i) j = d from hw' i)
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add,dotProduct_add,hx,hy,mul_add]
    | smul t x _ hx => rw [dotProduct_smul,dotProduct_smul,hx,smul_eq_mul,smul_eq_mul,mul_left_comm]
  have e := haux (f z) (by rw [hspan]; exact Submodule.subset_span ⟨z,rfl⟩)
  change (∑ j, (w j:ℚ) * (a z j:ℚ)) = (d:ℚ) * (∑ j, c j * (a z j:ℚ)) at e
  rw [hc,mul_one] at e
  exact_mod_cast e

def entries (H m : ℕ) := (2*H+1)^m * (2*H+1)^m

theorem entry {A m H : ℕ} (z : Label A m) (j : Fin (H+1)) :
    (slice z j).card ≤ entries H m := by
  have h : slice z j ⊆ ball H m := by
    intro u hu
    rw [mem_ball,(mem_slice z j u).mp hu |>.1]
    omega
  refine (card_le_card h).trans ((card_filter_le _ _).trans ?_)
  simp only [card_product,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,
    Int.card_Icc,entries]
  rw [show ((H:ℤ)+1 - -(H:ℤ)).toNat = 2*H+1 by omega]

def bits (H m : ℕ) :=
  let n := H+1
  let b := (2*H+1)*m + (2*H+1)*m
  n+b+(n+(n+(b+b)))*n

theorem bound_bits (H m : ℕ) : bound (H+1) (entries H m) ≤ 2^bits H m := by
  have hn : H+1 ≤ 2^(H+1) := Nat.lt_two_pow_self.le
  have he : (2*H+1)^m ≤ 2^((2*H+1)*m) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hb := Nat.mul_le_mul he he
  unfold bits
  dsimp only
  rw [pow_add,pow_add,pow_mul,pow_add 2 (H+1) (_+(_+_)),pow_add 2 (H+1) (_+_),pow_add 2 (_+_) (_+_),pow_add 2 ((2*H+1)*m) ((2*H+1)*m)]
  exact Nat.mul_le_mul (Nat.mul_le_mul hn hb)
    (Nat.pow_le_pow_left (Nat.mul_le_mul hn (Nat.mul_le_mul hn (Nat.mul_le_mul hb hb))) _)

theorem bounded_level (A n : ℕ) :
    ∃ l : Lifted.Level A (n+1), l.D ≤ 2^bits (cutoff A (n+1)) (n+1) ∧
      ∀ j, (l.weight j).natAbs ≤ 2^bits (cutoff A (n+1)) (n+1) := by
  let H := cutoff A (n+1)
  let a := fun z : Label A (n+1) => fun j : Fin (H+1) => ((slice z j).card:ℤ)
  obtain ⟨c,hc⟩ := common_weights A n
  obtain ⟨d,hd,hd',w,hw,hw'⟩ := simultaneous a
    (B := entries H (n+1)) (fun z j => entry z j) (by omega)
    (by unfold entries; positivity) c (by
      intro z
      simp only [a,Int.cast_natCast]
      exact hc z)
  have hdpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hsize := hd'.trans (bound_bits _ _)
  rcases le_or_gt 0 d with h|h
  · refine ⟨⟨d.natAbs,hdpos,w,fun z => ?_⟩,hsize,fun j => (hw j).trans (bound_bits _ _)⟩
    rw [Int.natCast_natAbs,abs_of_nonneg h]
    exact hw' z
  · refine ⟨⟨d.natAbs,hdpos,fun j => -w j,fun z => ?_⟩,hsize,fun j => ?_⟩
    · simp only [neg_mul,sum_neg_distrib,Int.natCast_natAbs,abs_of_neg h]
      exact congrArg Neg.neg (hw' z)
    · rw [Int.natAbs_neg]
      exact (hw j).trans (bound_bits _ _)

end ECSolve.ShortBox.WeightBounds
