import ECSolve.PaperBranchEvaluate
import ECSolve.PaperCounts

/-! Count the branch evaluations in the signed half-grid expansion.
The count includes both common extrapolation indices and the endpoint signs. -/
namespace ECSolve.PaperRate
open ShortBox ShortBox.Endpoint Finset
open ECIdentity.HalfGrid (Choices choices_card)
variable {d e : ℕ}

def queries (P : Plan ℂ (d+d) (2*width e)) (J : Fin d → ℕ) (r l₀ l₁ A : ℕ) :=
  ∑ _ : Choices J, ∑ _ ∈ range (l₀+1), ∑ i ∈ range (l₁+1),
    ∑ _ : Fin d → Bool, (branches P (8*r*r) (A+i)).indices.card

theorem queries_eq (P : Plan ℂ (d+d) (2*width e)) (J : Fin d → ℕ) (r l₀ l₁ A : ℕ) :
    queries P J r l₀ l₁ A =
      Fintype.card (Groups J) * ((l₀+1)*((l₁+1)*(2^d*(2^(d+d)*paths P)))) := by
  simp only [queries,branches,Expansion.interval_size,sum_const,card_univ,card_range,
    smul_eq_mul,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,choices_card]
  simp [Groups,Fintype.card_pi]

theorem log_round (x : ℕ) : 2^Nat.clog 2 (x+1) ≤ 2*(x+1) := by
  by_cases hx : x = 0
  · subst x; simp
  have h := Nat.pow_pred_clog_lt_self 2 (show 1 < x+1 by omega)
  have he := Nat.clog_pos (by decide : 1 < 2) (show 1 < x+1 by omega)
  calc
    _ = 2*2^(Nat.clog 2 (x+1)).pred := by
      rw [← pow_succ']
      exact congrArg (fun a : ℕ => 2^a) (Nat.succ_pred_eq_of_pos he).symm
    _ ≤ _ := Nat.mul_le_mul_left _ h.le

theorem path_factor {L s : ℕ} (hl : 2 ≤ L) (he : e+1 ≤ L^s)
    (P : Plan ℂ (d+d) (2*width e)) (hp : Scheduled P) :
    2^d*(2^(d+d)*paths P) ≤ (L^d)^(81+8*s) := by
  have h : 2^Nat.clog 2 (e+1) ≤ L^(s+1) :=
    (log_round e).trans (by rw [pow_succ']; exact Nat.mul_le_mul hl he)
  refine (Nat.mul_le_mul_left _ hp.2).trans ?_
  unfold pathBits
  rw [← pow_mul,← pow_add,show d+(d+d)*(36+4*Nat.clog 2 (e+1)) =
    73*d + Nat.clog 2 (e+1)*(8*d) by ring,pow_add,pow_mul 2 (Nat.clog 2 (e+1))]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (Nat.pow_le_pow_left h _)).trans_eq ?_
  rw [← pow_mul,← pow_add]
  congr 1
  ring

theorem branch_budget {n s t k : ℕ} (hl : 2 ≤ Nat.clog 2 n)
    (hd : d ≤ dimension n) (he : e+1 ≤ Nat.clog 2 n ^ s)
    (P : Plan ℂ (d+d) (2*width e)) (hp : Scheduled P)
    (J : Fin d → ℕ) (r l₀ l₁ A : ℕ)
    (hg : Fintype.card (Groups J) ≤ windows t (dimension n) n)
    (work : ℕ) (hw : (l₀+1)*((l₁+1)*work) ≤ overhead k n) :
    queries P J r l₀ l₁ A * work ≤ overhead k n * windows (t+81+8*s) (dimension n) n := by
  have hf := (path_factor hl he P hp).trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega : 0 < Nat.clog 2 n) hd) _)
  rw [queries_eq]
  calc
    _ = (l₀+1)*((l₁+1)*work) * (Fintype.card (Groups J) * (2^d*(2^(d+d)*paths P))) := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul hw
      refine (Nat.mul_le_mul hg hf).trans_eq ?_
      unfold windows
      rw [mul_assoc,← pow_add,add_assoc t]

end ECSolve.PaperRate
