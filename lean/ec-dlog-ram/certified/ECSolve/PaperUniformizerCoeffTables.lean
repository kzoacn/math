import ECSolve.PaperUniformizerCoeffRun

namespace ECSolve.FineDigits.Newton.Formula.Setup
open TraceRead ECIdentity Digits Signed Finset
open PaperRate PaperRate.LiftedSearch Normalize Primary TraceCRT.BinaryPT

theorem signs_bound (D : CurveInput) :
    Fintype.card (Degree.Signs (width D)) ≤ overhead 15 (bitSpan D.q) := by
  rw [Fintype.card_fun,Fintype.card_bool,column_count,overhead,← pow_mul]
  have h : width D ≤ 5*ceilSqrt (bitSpan D.q) := places_bound (bitSpan_gt_one _)
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem choices_bound (D : CurveInput) {g : ℕ}
    (w : Word (input D).B (input D).d) (j : Edge.Step w)
    (hg : (input D).d*g ≤ 5*ceilSqrt (bitSpan D.q)) :
    Fintype.card (Fin (Edge.quotientCount w j.val) → Choice g) ≤ overhead 13 (bitSpan D.q) := by
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,Fintype.card_fin,overhead,← pow_mul]
  have hd : (input D).d ≤ 4*ceilSqrt (bitSpan D.q) := dim_bound _
  apply (Nat.pow_le_pow_right (by omega : 0 < g+1+1) (Edge.counts j.isLt).2.1).trans
  apply (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem sum_budget (c : ℕ) : ∃ s, ∀ (D : CurveInput) (g : ℕ)
    (w : Word (input D).B (input D).d)
    (f : Degree.Signs (width D) → Fin (width D) → (j : Edge.Step w) →
      (Fin (Edge.quotientCount w j.val) → Choice g) → ℕ),
    let n := bitSpan D.q
    (input D).d*g ≤ 5*ceilSqrt n →
    (∀ ε i j q, f ε i j q ≤ overhead c n*(input D).B^6) →
    (∑ ε, ∑ i, ∑ j, ∑ q, f ε i j q) ≤ overhead s n*(input D).B^6 := by
  have h (k : ℕ) : Low (fun _ n => overhead k n) := ⟨k,fun _ _ _ => le_rfl⟩
  obtain ⟨s,hs⟩ := (h 15).mul (Low.width_low.mul (((Low.const 2).mul Low.dim_low).mul
    ((h 13).mul (h c))))
  refine ⟨s,fun D g w f hg hf => ?_⟩
  let n := bitSpan D.q
  let X := (input D).B^6
  apply le_trans _ (Nat.mul_le_mul_right X (hs 0 n (bitSpan_gt_one _)))
  change _ ≤ overhead 15 n*(width D*(2*(input D).d*(overhead 13 n*overhead c n)))*X
  rw [mul_assoc (overhead 15 n),mul_assoc (width D),mul_assoc (2*_),
    mul_assoc (overhead 13 n)]
  have aux {α : Type} [Fintype α] (F : α → ℕ) (b c : ℕ)
      (hc : Fintype.card α ≤ c) (hf : ∀ i, F i ≤ b) : ∑ i, F i ≤ c*b := by
    apply (sum_le_sum (s := univ) fun i _ => hf i).trans
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  exact aux _ _ _ (signs_bound D) fun ε =>
    aux _ _ _ (Fintype.card_fin _).le fun i =>
    aux _ _ _ ((Fintype.card_fin _).le.trans (schedule_length w)) fun j =>
    aux _ _ _ (choices_bound D w j hg) (hf ε i j)

theorem tables_budget (c h₀ : ℕ) : ∃ s, ∀ (D : CurveInput) (g A : ℕ),
    let n := bitSpan D.q
    let M := 2*FineDigits.order (input D).B (input D).d (radix D) (width D)
    ∀ {F : Type} [Field F]
      (unit : Degree.Signs (width D) → List F) (rows : Degree.Signs (width D) → List (List F))
      (w : Word (input D).B (input D).d)
      (nodes : Degree.Signs (width D) → Fin (width D) → (j : Edge.Step w) →
        (Fin (Edge.quotientCount w j.val) → Choice g) → List F)
      (ha : 0 < width D) (h : Col (width D) → ℕ),
      h (Digits.first ha) = 0 → (∀ i, h i ≤ 6*width D+2) →
      (input D).d*g ≤ 5*ceilSqrt n → A.log2 ≤ overhead c n →
      (∀ ε i j q, (nodes ε i j q).length ≤ overhead h₀ n*(input D).B^2) →
      (∑ ε, ∑ i, ∑ j, ∑ q,
        (run (radix_gt_two D) w j ha h q A M (unit ε) (rows ε) (nodes ε i j q)).cost) ≤
        overhead s n*(input D).B^6 := by
  obtain ⟨b,hb⟩ := run_budget c h₀
  obtain ⟨s,hs⟩ := sum_budget b
  refine ⟨s,fun D g A {F} _ unit rows w nodes ha h hzero hbound hg hA hz => ?_⟩
  exact hs D g w _ hg fun ε i j q => hb D g A _ _ _ w j ha h q hzero hbound hg hA (hz ε i j q)

end ECSolve.FineDigits.Newton.Formula.Setup
