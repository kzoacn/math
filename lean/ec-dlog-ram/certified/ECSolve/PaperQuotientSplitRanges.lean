import ECSolve.PaperQuotientSplitProduct

namespace ECSolve.FineDigits.Signed
open ECIdentity Boxes Finset
variable {R : Type*} [CommRing R] {M B g j : ℕ} {t : R} {z : Rˣ} {ν k : ℤ}

theorem window (ht : t^(M+1) = 0) (hB : 0 < B) (hj : j ≤ g)
    (hn : band B M g j ν k (mono t z ν k) ≠ 0) :
    ν.natAbs * (2*k+1).natAbs ≤ 2*M ∧ ν.natAbs^2 ≤ 2*M := by
  have he : (energy ν k).toNat ≤ M := by
    by_contra! he
    exact hn (by simp [mono,pow_eq_zero_of_le he ht,band,half])
  have hν : ν*(ν+1) = 2*(ν*(ν+1)/2) := by
    have hh := Duplication.twice_degree (-ν)
    have hd : 2 ∣ ν*(ν+1) := ⟨(Duplication.degree (-ν):ℤ),by linarith⟩
    exact (Int.mul_ediv_cancel' hd).symm
  have hk : ν^2 + ν*(2*k+1) ≤ 2*M := by
    unfold energy at he
    have he' : ν*(ν+1)/2 + ν*k ≤ M := by omega
    linarith
  have hs : 0 ≤ ν*(2*k+1) := by
    rcases orientation hB hj hn with h|h
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  rw [← Int.natAbs_mul,← Int.natAbs_pow,← Int.ofNat_le,Int.natAbs_of_nonneg hs,
    ← Int.ofNat_le,Int.natAbs_of_nonneg (sq_nonneg _)]
  push_cast
  constructor <;> nlinarith

theorem sandwich (hB : 0 < B) (hj : j ≤ g)
    (hn : band B M g j ν k (mono t z ν k) ≠ 0) :
    B^(2*j)*(2*k+1).natAbs ≤ 8*M*ν.natAbs ∧
      (j < g → 8*M*ν.natAbs ≤ B^(2*(j+1))*(2*k+1).natAbs) := by
  have hm := Nat.pow_le_pow_right hB (by omega : 2*j ≤ 2*(j+1))
  have hc : (B:ℤ)^(2*j) ≤ (B:ℤ)^(2*(j+1)) := by exact_mod_cast hm
  have ho := orientation hB hj hn
  simp only [band,half,hj,ite_true,slope,decide_eq_true_eq] at hn
  zify
  rcases ho with ⟨hν,hk⟩ | ⟨hν,hk⟩
  · simp only [abs_of_pos hν,abs_of_nonneg (by omega : 0 ≤ 2*k+1)]
    have := mul_le_mul_of_nonneg_right hc (by omega : 0 ≤ 2*k+1)
    by_cases hh : j+1 ≤ g <;>
      simp only [hh,ite_true,ite_false,decide_eq_true_eq] at hn <;>
      split_ifs at hn <;> simp only [sub_self, ne_eq, not_true_eq_false] at hn <;>
      constructor <;> intros <;> omega
  · simp only [abs_of_neg hν,abs_of_neg (by omega : 2*k+1 < 0)]
    have := mul_le_mul_of_nonpos_right hc (by omega : 2*k+1 ≤ 0)
    by_cases hh : j+1 ≤ g <;>
      simp only [hh,ite_true,ite_false,decide_eq_true_eq] at hn <;>
      split_ifs at hn <;> simp only [sub_self, ne_eq, not_true_eq_false] at hn <;>
      constructor <;> intros <;> first | omega | linarith

theorem bounds (ht : t^(M+1) = 0) (hB : 0 < B) (hj : j ≤ g)
    (hn : band B M g j ν k (mono t z ν k) ≠ 0) {D : ℕ} (hc : M ≤ D*(B^g)^2) :
    ν.natAbs ≤ B^j * Slope.slack B D ∧
      k.natAbs ≤ B^(2*g-j) * Slope.slack B D := by
  obtain ⟨hw,hs⟩ := window ht hB hj hn
  obtain ⟨hl,hu⟩ := sandwich hB hj hn
  constructor
  · rcases hj.eq_or_lt with rfl|hj
    · by_contra! hf
      have hh := Nat.pow_lt_pow_left hf (by decide : 2 ≠ 0)
      rw [mul_pow] at hh
      have hd : 2*D ≤ Slope.slack B D ^ 2 := by unfold Slope.slack; nlinarith
      nlinarith [Nat.mul_le_mul_left ((B^j)^2) hd]
    have hM : 0 < M := by
      have : 0 < (2*k+1).natAbs := by omega
      have : 0 < B^(2*j)*(2*k+1).natAbs := by positivity
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he] at hl
      simp at hl
      omega
    have hh := (Nat.mul_le_mul_right ν.natAbs (hu hj)).trans
      (show _ ≤ B^(2*(j+1))*(2*M) by
        rw [mul_assoc,mul_comm (2*k+1).natAbs]; exact Nat.mul_le_mul_left _ hw)
    rw [mul_comm 2 (j+1),pow_mul] at hh
    have hk : ν.natAbs ≤ B^(j+1) := by
      by_contra! hh'
      have hh'' := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hh' (by decide : 2 ≠ 0)) hM
      nlinarith
    rw [pow_succ] at hk
    exact hk.trans (Nat.mul_le_mul_left _ (by unfold Slope.slack; omega))
  · have hh := (Nat.mul_le_mul_right (2*k+1).natAbs hl).trans
      (show _ ≤ 8*M*(2*M) by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hw)
    rw [mul_comm 2 j,pow_mul] at hh
    have hq : B^j*(2*k+1).natAbs ≤ 4*M := by nlinarith
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hB : 0 < B^j)
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega),mul_comm 2 g,pow_mul]
    apply (Nat.mul_le_mul_left (B^j) (by omega : k.natAbs ≤ (2*k+1).natAbs)).trans
    have hh : 4*D ≤ Slope.slack B D := by unfold Slope.slack; omega
    nlinarith [Nat.mul_le_mul_left ((B^g)^2) hh]

end ECSolve.FineDigits.Signed
