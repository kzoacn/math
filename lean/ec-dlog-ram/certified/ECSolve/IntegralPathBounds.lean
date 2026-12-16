import ECSolve.IntegralGaussPack

/-!
# State heights along an arbitrary integer move list

The initial even denominator is kept throughout the computation. The
integer matrices in a basis move need only have bounded entries. They
may be unrelated, so no conditional validity test is needed to justify
a binary implementation of the fold.
-/

namespace ECSolve.Integral.Path

open Matrix ECSolve.Gauss ECSolve.TraceCRT.BinaryPT
open BinaryEC BinaryEC.Poisson BinaryEC.ThetaPoisson
open BinaryEC.ThetaBox hiding encode

variable {d D H L : ℕ} {p : QPoint d}

def vectorDen (x : Ax d → ℚ) := ∏ i, (x i).den

def stateDenom (x : QPoint d) :=
  2 * (vectorDen x.a * (vectorDen x.w * x.φ.den))

def stateDenomBits (d H : ℕ) := 1 + (H*(d+1) + (H*(d+1)+H))

theorem vector_denom (x : Ax d → ℚ) (hx : (encode x).width ≤ H) :
    Denom (vectorDen x) (H*(d+1)) := by
  constructor
  · exact Finset.prod_pos (fun i _ => (x i).den_pos)
  · rw [vectorDen, pow_mul, ← axes_card (d := d), ← Finset.card_univ,
      ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro i _
    exact (RatBound.of_width (x i)).den.trans (Nat.pow_le_pow_right (by decide)
      ((axis_entry_width x i).trans hx))

theorem state_denom (hp : (encode p).width ≤ H) :
    Denom (stateDenom p) (stateDenomBits d H) := by
  rw [point_width] at hp
  have hφ : Denom p.φ.den H := ⟨p.φ.den_pos, (RatBound.of_width p.φ).den.trans
    (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have h₂ : Denom 2 1 := ⟨by decide,by decide⟩
  exact h₂.mul ((vector_denom p.a (by omega)).mul ((vector_denom p.w (by omega)).mul hφ))

theorem state_grid (p : QPoint d) : StateGrid (stateDenom p) p.value := by
  have hv (x : Ax d → ℚ) (i : Ax d) : (x i).den ∣ vectorDen x :=
    Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
  have hφ : p.φ.den ∣ stateDenom p :=
    dvd_trans (dvd_mul_left _ _) (dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _))
  constructor
  · intro i
    exact (rational_grid _).enlarge ((hv p.a i).trans
      (dvd_trans (dvd_mul_right _ _) (dvd_mul_left _ _)))
  · intro i
    exact (rational_grid _).enlarge ((hv p.w i).trans
      (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _))))
  · exact (rational_grid _).enlarge
      (hφ.trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_left _ _)))

theorem state_bound (hp : (encode p).width ≤ H) : StateBound ((2 : ℝ)^H) p.value := by
  rw [point_width] at hp
  have h (x : ℚ) (hx : (encode x).width ≤ H) : |(x : ℝ)| ≤ (2 : ℝ)^H := by
    rw [← Complex.norm_ratCast]
    exact (Program.rational_size x).trans (pow_le_pow_right₀ (by norm_num) hx)
  constructor
  · exact one_le_pow₀ (by norm_num)
  · intro i
    exact h (p.a i) ((axis_entry_width _ _).trans (by omega))
  · intro i
    exact h (p.w i) ((axis_entry_width _ _).trans (by omega))
  · exact (h p.φ (by omega)).trans
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))

theorem matrix_bound {M : ZMat d} (hM : (encode M).width ≤ L) :
    Within (complexMat M) ((2 : ℝ)^L) := by
  intro i j
  have he := (axis_matrix_entry_width M i j).trans hM
  rw [width_encode_int] at he
  have hz : (M i j).natAbs ≤ 2^L := (Nat.size_le.mp (by omega)).le
  rw [complex_entry, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast hz

theorem basis_center (S : Basis d) (p : QPoint d) :
    (QPoint.basis S p).value.a = realMat S.W *ᵥ p.value.a := by
  simp only [QPoint.value, QPoint.basis, vec_eq, lift_mul, realify_integer]

theorem basis_frequency (S : Basis d) (p : QPoint d) :
    (QPoint.basis S p).value.w = realMat S.Uᵀ *ᵥ p.value.w := by
  simp only [QPoint.value, QPoint.basis, vec_eq, lift_mul]
  rfl

theorem basis_grid (S : Basis d) (hg : StateGrid D p.value) :
    StateGrid D (QPoint.basis S p).value := by
  constructor
  · rw [basis_center]
    exact Grid.matrix _ hg.center
  · rw [basis_frequency]
    exact Grid.matrix _ hg.frequency
  · exact hg.phase

theorem basis_bound (S : Basis d) {B Q : ℝ} (hb : StateBound B p.value)
    (hq : 0 ≤ Q) (hU : Within (complexMat S.U) Q) (hW : Within (complexMat S.W) Q) :
    StateBound (B * gain (Fintype.card (Ax d)) Q) (QPoint.basis S p).value := by
  let r := Fintype.card (Ax d)
  have hp := zero_le_one.trans hb.one
  have he : (r : ℝ)*Q*B ≤ B*gain r Q := by
    rw [mul_comm _ B]
    apply mul_le_mul_of_nonneg_left _ hp
    unfold gain
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hq)]
  constructor
  · exact one_le_mul_of_one_le_of_one_le hb.one (gain_one _ hq)
  · intro i
    rw [basis_center]
    exact (absolute_dot (real_bound hW i) hb.center).trans he
  · intro i
    rw [basis_frequency]
    exact (absolute_dot (x := realMat S.Uᵀ i) (fun j => real_bound hU j i) hb.frequency).trans he
  · exact (hb.mono (le_mul_of_one_le_right hp (gain_one _ hq))).phase

theorem move_bound {B : ℝ} (hg : StateGrid D p.value) (he : 2 ∣ D)
    (hb : StateBound B p.value) (m : Move d) (hm : (encode m).width ≤ L) :
    StateGrid D (m.apply p).value ∧
      StateBound (B * gain (d+1) ((2 : ℝ)^L)) (m.apply p).value := by
  have hq : 0 ≤ (2 : ℝ)^L := by positivity
  have hr : d+1 = Fintype.card (Ax d) := axes_card.symm
  cases m with
  | basis S =>
    rw [move_basis_width, basis_width] at hm
    simp only [Move.apply]
    exact ⟨basis_grid S hg, by
      simpa only [axes_card] using basis_bound S hb hq
        (matrix_bound (by omega)) (matrix_bound (by omega))⟩
  | shift M =>
    rw [move_shift_width] at hm
    simp only [Move.apply, QPoint.shift_val]
    exact ⟨hg.shift he M, by
      simpa only [axes_card] using hb.shift hq (matrix_bound (M := M) (by omega))⟩
  | rotate =>
    simp only [Move.apply, QPoint.rotate_val]
    exact ⟨hg.turn,hb.turn (gain_lower _ hq)⟩

theorem path_bound (path : List (Move d)) (hp : (encode p).width ≤ H)
    (hm : ∀ m ∈ path, (encode m).width ≤ L) :
    StateGrid (stateDenom p) (push path p).value ∧
      StateBound ((2 : ℝ)^H * gain (d+1) ((2 : ℝ)^L)^path.length) (push path p).value := by
  induction path with
  | nil =>
    simpa only [push, List.foldr_nil, List.length_nil, pow_zero, mul_one] using
      And.intro (state_grid p) (state_bound hp)
  | cons m path ih =>
    obtain ⟨hg,hb⟩ := ih (fun w hw => hm _ (List.mem_cons_of_mem _ hw))
    rw [List.length_cons, pow_succ, ← mul_assoc]
    exact move_bound hg (dvd_mul_right _ _) hb m (hm _ List.mem_cons_self)

end ECSolve.Integral.Path
