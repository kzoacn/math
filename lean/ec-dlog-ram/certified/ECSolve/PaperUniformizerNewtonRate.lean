import ECSolve.PaperUniformizerNewton

namespace ECSolve.FineDigits.Newton
open PaperRate PaperRate.LiftedSearch Primary TraceCRT.BinaryPT Expand

theorem power_estimate (M b : ℕ) :
    powerWork M b + 12 + 6 ≤ (10000*(b+1))*(M+1)^3 := by
  unfold powerWork Jet.rate
  nlinarith [Nat.zero_le (b*M^3),Nat.zero_le (b*M^2),Nat.zero_le (b*M),
    Nat.zero_le (M^3),Nat.zero_le (M^2)]

def setupFactor (m n b : ℕ) := 2+(m+1)*(n+n*n+1)*(10000*(b+1))
def evalFactor (m n : ℕ) := 2+(m+1)*(n+n*n+1)*32

theorem table_estimate (M b m n : ℕ) :
    tableWork M b m n ≤ setupFactor m n b * (M+1)^3 := by
  unfold tableWork setupFactor
  rw [add_mul 2,mul_assoc ((m+1)*_) (10000*_)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
    (Nat.mul_le_mul_left _ (power_estimate M b))

theorem eval_estimate (M m n : ℕ) :
    evalWork M m n ≤ evalFactor m n * (M+1) := by
  unfold evalWork evalFactor
  rw [add_mul 2,mul_assoc ((m+1)*_) 32]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
    (Nat.mul_le_mul_left _ (by omega))

theorem tags_low : Low (fun _ n => edgeTags (places n)) := by
  have ht := (Low.const 3).mul Low.width_low
  have hs := ht.mono (g := fun _ n => 3*places n-1) (fun _ _ _ => Nat.sub_le _ _)
  exact ((Low.const 3).add ((Low.const 3).mul hs)).add ((Low.const 2).mul (hs.pow 2))

theorem mixed_budget (b₀ n₀ : ℕ) : ∃ j k, ∀ (D : CurveInput) (b n : ℕ),
    let M := 2*order (input D).B (input D).d (radix D) (width D)
    let q := bitSpan D.q
    b ≤ overhead b₀ q → n ≤ overhead n₀ q →
    tableWork M b (edgeTags (width D)) n ≤ overhead j q*(input D).B^6 ∧
    evalWork M (edgeTags (width D)) n ≤ overhead k q*(input D).B^2 := by
  obtain ⟨l,hl⟩ := order_le
  have h (i : ℕ) : Low (fun _ n => overhead i n) := ⟨i,fun _ _ _ => le_rfl⟩
  have ht := (tags_low.add (Low.const 1)).mul (((h n₀).add ((h n₀).mul (h n₀))).add (Low.const 1))
  have hu := (Low.const 3).mul (h l)
  obtain ⟨j,hj⟩ := ((Low.const 2).add (ht.mul ((Low.const 10000).mul
    ((h b₀).add (Low.const 1))))).mul (hu.pow 3)
  obtain ⟨k,hk⟩ := ((Low.const 2).add (ht.mul (Low.const 32))).mul hu
  refine ⟨j,k,fun D b n hb hn => ?_⟩
  let q := bitSpan D.q
  let M := 2*order (input D).B (input D).d (radix D) (width D)
  have hq : 1 < q := bitSpan_gt_one _
  have hy := (input D).hb.pos
  have hm := (hl D).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Admissible.grouped_bounds (selector D.presentation.p) q).1 2))
  have hx : M+1 ≤ 3*overhead l q*(input D).B^2 := by
    have hp : 0 < overhead l q * (input D).B^2 := by unfold overhead; positivity
    change _ ≤ overhead l q * (input D).B^2 at hm
    unfold M
    rw [mul_assoc]
    omega
  have h₁ : setupFactor (edgeTags (width D)) n b * (3*overhead l q)^3 ≤ overhead j q := by
    apply le_trans _ (hj 0 q hq)
    change _ ≤ setupFactor (edgeTags (width D)) (overhead n₀ q) (overhead b₀ q) *
      (3*overhead l q)^3
    unfold setupFactor
    gcongr
  have h₂ : evalFactor (edgeTags (width D)) n * (3*overhead l q) ≤ overhead k q := by
    apply le_trans _ (hk 0 q hq)
    change _ ≤ evalFactor (edgeTags (width D)) (overhead n₀ q) * (3*overhead l q)
    unfold evalFactor
    gcongr
  constructor
  · apply (table_estimate _ _ _ _).trans
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 3)).trans
    rw [mul_pow _ ((input D).B^2),← pow_mul,← mul_assoc]
    exact Nat.mul_le_mul_right _ h₁
  · apply (eval_estimate _ _ _).trans
    apply (Nat.mul_le_mul_left _ hx).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ h₂

end ECSolve.FineDigits.Newton
