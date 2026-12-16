import ECSolve.PaperThetaPair
import ECSolve.PaperThetaReduction
import ECSolve.PaperThetaCusps
import ECSolve.PaperTerminal

/-! The rational common shell identity with the explicit cutoff from §5.1. -/
noncomputable section
namespace ECSolve.ShortBox.Theta
open Jacobi UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups
variable {A : ℕ} (z : Label A 1)

theorem entries {a : ℤ} (h : (a : ZMod (level A)) = 1) :
    ∃ k : ℤ, a = 1+4*((A:ℤ)^2+1)*k := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-1) (level A)).mp
    (by rw [Int.cast_sub,h,Int.cast_one,sub_self])
  unfold level at hk
  push_cast at hk
  exact ⟨k,by linarith⟩

theorem matrix_law (a b c d i j k : ℤ)
    (ha : a = 1+4*((A:ℤ)^2+1)*i) (hc : c = 4*((A:ℤ)^2+1)*j)
    (hd : d = 1+4*((A:ℤ)^2+1)*k) (det : a*d-b*c = 1) (τ : ℍ) :
    pair (-(A:ℂ)) (offset z) 0 (2*scale A*frac a b c d τ) =
      (c*(τ:ℂ)+d) * theta z τ := by
  let B := (A:ℤ)^2+1
  let r := ((z 0).val:ℤ)
  let t := 2*scale A*(τ:ℂ)
  have hs : (B:ℂ) = scale A := by unfold scale B; push_cast; rfl
  have hx : scale A * offset z = r := by
    unfold offset r
    rw [mul_div_cancel₀ _ (scale_ne A)]
    simp
  have hex : 2*scale A*frac a b c d τ = frac a (2*B*b) (2*j) d t := by
    unfold frac t
    rw [hc]
    push_cast
    unfold scale B
    push_cast
    rw [← mul_div_assoc]
    congr 1 <;> ring
  have hdet : a*d-(2*B*b)*(2*j) = 1 := by unfold B; rw [hc] at det; linarith
  have h₁ : a = 1+4*(B*i) := by unfold B; rw [ha]; ring
  have h₂ : d = 1+4*(B*k) := by unfold B; rw [hd]; ring
  have h₃ : (2*B*b)%2 = 0 := by rw [mul_assoc]; omega
  have ph : phase a (2*j) = 1 := by
    unfold phase
    split_ifs <;> first | omega | rfl
  have he : (a:ℂ)*offset z = offset z + ((4*i*r:ℤ):ℂ) := by
    rw [h₁]
    push_cast
    rw [hs,← hx]
    ring
  have hf : ((2*B*b:ℤ):ℂ)*offset z = 2*((b*r:ℤ):ℂ) := by
    push_cast
    rw [hs,← hx]
    ring
  have hg : ((2*j:ℤ):ℂ)*t+d = (c:ℂ)*τ+d := by
    rw [hc]
    unfold t scale
    push_cast
    ring
  rw [hex,law t (regular (im_scaled A τ)) _ _ _ _ _ _ _ hdet (by omega) (by omega)
    (by omega),ph,one_mul,hg,mul_zero,add_zero,mul_zero,add_zero,he,hf,
    pair_shift A _ t (im_scaled A τ) _ _ r hx,theta_pair]

theorem transforms : Transforms z := by
  intro g hg
  obtain ⟨γ,hγ,rfl⟩ := Subgroup.mem_map.mp hg
  obtain ⟨ha,hd,hc⟩ := (Gamma1_mem _ _).mp hγ
  obtain ⟨i,hi⟩ := entries ha
  obtain ⟨k,hk⟩ := entries hd
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  unfold level at hj
  push_cast at hj
  have hdet := γ.property
  rw [Matrix.det_fin_two] at hdet
  funext τ
  change (theta z ∣[(1:ℤ)] γ) τ = theta z τ
  rw [SL_slash_apply,zpow_neg,zpow_one,theta_pair]
  have he : ((γ • τ : ℍ):ℂ) = frac (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) τ := by
    rw [coe_specialLinearGroup_apply]
    simp [frac]
  rw [he,matrix_law z _ _ _ _ i j k hi hj hk hdet τ]
  have hn := regular τ.im_pos (γ 1 0) (γ 1 1) (by
    by_contra! h
    simp [h.1,h.2] at hdet)
  simp [denom]
  field_simp


/-- Rational part of Lemma 5.1. No restrictions on A are required. -/
theorem common_weights (A m : ℕ) :
    ∃ c : Fin (cutoff A (m+1)+1) → ℚ, ∀ z : Label A (m+1), ∑ j, c j * coeff A z j = 1 :=
  weights_of_transform m transforms

theorem prime_weights (A m : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ p : ℕ, ∀ [Fact p.Prime], ¬ p ∣ D →
      ∃ w : Fin (cutoff A (m+1)+1) → ZMod p, ∀ z : Label A (m+1),
        ∑ j, w j * counts A (cutoff A (m+1)) (ZMod p) z j = 1 := by
  obtain ⟨c,hc⟩ := common_weights A m
  exact reduce c hc

theorem shell_law (K : Type) [Field K] [CharZero K] (m : ℕ) : ShellLaw K (m+1) := by
  intro a _ _ b hb
  obtain ⟨c,hc⟩ := common_weights a m
  have hw (v : Label a (m+1)) :
      ∑ j, (c j:K) * counts a (cutoff a (m+1)) K v j = 1 := by
    have h : ∑ j, c j * counts a (cutoff a (m+1)) ℚ v j = 1 := by
      simpa only [truncate] using hc v
    unfold counts at h ⊢
    exact_mod_cast congrArg (Rat.cast : ℚ → K) h
  calc
    _ = ∑ v, (∑ j, (c j:K) * counts a (cutoff a (m+1)) K v j) * b v := by
        simp_rw [hw,one_mul]
    _ = 0 := by
      simp_rw [Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum,hb,mul_zero]

theorem complex_box (m e : ℕ) :
    ∃ p : Plan ℂ (m+1) (2 * width e), fromShells p ∧
      2^(m+1) * paths p ≤ 2^((m+1)*(36+4*Nat.clog 2 (e+1))) ∧
      ∀ a b X : Vec (m+1), (∀ i, a i ≤ b i) → (∀ i, |a i| ≤ width e) →
        (∀ i, |b i| ≤ width e) → (∑ i, (X i)^2) ≤ ((m+1:ℕ):ℤ)*width e^2 →
          box p a b X = ∏ i, if a i ≤ X i ∧ X i < b i then (1:ℂ) else 0 :=
  scheduled_box (shell_law ℂ m) e

end ECSolve.ShortBox.Theta
