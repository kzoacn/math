import ECSolve.PrimaryInput
import ECSolve.TraceCRTMachine

/-!
# Size of the explicit field and curve codes

The fixed coefficient count is d. The combined width of d residues is
linear in the bit length of p^d, even though p and d both vary.
-/

namespace ECSolve.Primary

open ECSolve.TraceCRT BinaryPT WeierstrassCurve

namespace Presentation

variable (B : Presentation)

theorem p_le_q : B.p ≤ B.q :=
  (pow_one B.p).symm.le.trans (Nat.pow_le_pow_right B.prime_p.pos B.degree_pos)

theorem q_size : 1 < B.q.size := Nat.lt_size.mpr (B.prime_p.two_le.trans B.p_le_q)

theorem degree_lt_size : B.degree < B.q.size :=
  Nat.lt_size.mpr (Nat.pow_le_pow_left B.prime_p.two_le B.degree)

theorem residue_budget : B.degree * (B.p.size + 2) ≤ 4 * B.q.size := by
  have hs : 1 < B.p.size := Nat.lt_size.mpr B.prime_p.two_le
  have h : 2^(B.p.size - 1) ≤ B.p := Nat.lt_size.mp (by omega)
  have he : (B.p.size-1)*B.degree < B.q.size := by
    rw [Nat.lt_size,pow_mul]
    exact Nat.pow_le_pow_left h B.degree
  calc
    _ ≤ B.degree * (4 * (B.p.size - 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 4 * ((B.p.size-1)*B.degree) := by ring
    _ ≤ _ := by omega

theorem vector_width (x : B.K) : (encode x).width ≤ 4 * B.q.size + 1 := by
  have h := width_encode_list_le (List.ofFn x.coeffs) (w := B.p.size+1)
    (fun z _ => width_encode_zmod_le z)
  rw [List.length_ofFn] at h
  exact h.trans (Nat.succ_le_succ B.residue_budget)

theorem width_le : (encode B).width ≤ 6*B.q.size+5 := by
  have h := width_encode_list_le B.modulus.cs (w := B.p.size+1)
    (fun z _ => width_encode_zmod_le z)
  rw [B.modulus.length,Nat.succ_mul] at h
  rw [B.encode_eq,width_encode_prod]
  dsimp only
  rw [width_encode_nat]
  rw [show B.p.size + 1 + 1 = B.p.size + 2 by omega] at h
  have := B.residue_budget
  have := Nat.size_le_size B.p_le_q
  omega

theorem size_q_le : B.q.size ≤ (encode B).width ^ 2 + 1 := by
  have h := length_le_width_encode B.modulus.cs
  rw [B.modulus.length] at h
  rw [B.encode_eq,width_encode_prod,pow_two]
  dsimp only
  rw [width_encode_nat]
  exact (size_pow_le B.p B.degree).trans (Nat.succ_le_succ (Nat.mul_le_mul (by omega) (by omega)))

theorem curve_width (W : Affine B.K) : (encode W).width ≤ 20*B.q.size+9 := by
  rw [Normalize.Bits.encode_curve]
  simp only [width_encode_prod]
  have := B.vector_width W.a₁
  have := B.vector_width W.a₂
  have := B.vector_width W.a₃
  have := B.vector_width W.a₄
  have := B.vector_width W.a₆
  omega

theorem point_width {W : Affine B.K} (P : W.Point) : (encode P).width ≤ 8*B.q.size+3 := by
  cases P with
  | zero =>
    change 1 ≤ _
    omega
  | some x y h =>
    change (encode x).width + (encode y).width + 1 ≤ _
    have := B.vector_width x
    have := B.vector_width y
    omega

end Presentation

namespace CurveInput

variable (D : CurveInput)

theorem width_le : D.word.width ≤ 42*D.q.size+23 := by
  rw [word,encode_eq]
  simp only [width_encode_prod]
  have := D.presentation.width_le
  have := D.presentation.curve_width D.W
  have := D.presentation.point_width D.P
  have := D.presentation.point_width D.Q
  unfold q
  omega

theorem bits_le : D.word.bits.length ≤ 84*D.q.size+46 := by
  rw [Tree.bits_length]
  have := D.width_le
  omega

theorem size_q_le : D.q.size ≤ D.word.width ^ 2 + 1 := by
  rw [word,encode_eq,width_encode_prod]
  exact D.presentation.size_q_le.trans (Nat.succ_le_succ
    (Nat.pow_le_pow_left (by dsimp only; omega) 2))

end CurveInput

end ECSolve.Primary
