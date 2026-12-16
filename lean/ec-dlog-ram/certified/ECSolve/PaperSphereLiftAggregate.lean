import ECSolve.PaperSphereLiftBudget
import ECSolve.PaperSphereLiftRecoverRate

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset ECIdentity FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup
open FineDigits.Signed.Compress FineDigits.Newton.Formula Digits

theorem branch_sum (c : ℕ) : ∃ b, ∀ (T : CurveInput)
    (w : Digits.Word (input T).B (input T).d)
    (f : Degree.Signs (LiftedSearch.width T) → (j : Edge.Step w) →
      (Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)) → ℕ) (X : ℕ),
    (∀ ε j q, f ε j q ≤ overhead c (bitSpan T.q)*X) →
    (∑ ε, ∑ j, ∑ q, f ε j q) ≤ overhead b (bitSpan T.q)*X := by
  have h (k : ℕ) : Low (fun _ n => overhead k n) := ⟨k,fun _ _ _ => le_rfl⟩
  obtain ⟨b,hb⟩ := (h 15).mul (((Low.const 2).mul Low.dim_low).mul ((h 13).mul (h c)))
  refine ⟨b,fun T w f X hf => ?_⟩
  let n := bitSpan T.q
  apply le_trans _ (Nat.mul_le_mul_right X (hb 0 n (bitSpan_gt_one _)))
  change _ ≤ overhead 15 n*(2*(input T).d*(overhead 13 n*overhead c n))*X
  rw [mul_assoc (overhead 15 n),mul_assoc (2*_),mul_assoc (overhead 13 n)]
  have aux {α : Type} [Fintype α] (F : α → ℕ) (b c : ℕ)
      (hc : Fintype.card α ≤ c) (hf : ∀ i, F i ≤ b) : ∑ i, F i ≤ c*b := by
    apply (sum_le_sum (s := univ) fun i _ => hf i).trans
    rw [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  exact aux _ _ _ (signs_bound T) fun ε =>
    aux _ _ _ ((Fintype.card_fin _).le.trans (schedule_length w)) fun j =>
    aux _ _ _ (choices_bound T w j (Sphere.depth_bound T)) (hf ε j)

theorem branchTables_budget : ∃ b, ∀ (T : CurveInput)
    (w : Digits.Word (input T).B (input T).d)
    (h : Col (LiftedSearch.width T) → ℕ)
    (t : ChartRows (LiftedSearch.width T) (oddInput T).presentation.K)
    (den : ℕ → ℕ), (∀ m, den m = (allLevel (Sphere.A T) m).D) →
    (∀ i, h i ≤ 6*LiftedSearch.width T+2) → t.1.1 ≤ 5 →
    (∑ ε, ∑ j : Edge.Step w, ∑ q : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T),
      (branchTable (oddInput T).presentation (Sphere.truncation T) (Sphere.A T) (Sphere.degree T)
        (Sphere.depth T) (Sphere.size_gt T) w (Sphere.forms (radix T) (width_pos T) h)
        t den ε j q).cost) ≤ overhead b (bitSpan T.q)*Sphere.Y (bitSpan T.q)^6 := by
  obtain ⟨c,hc⟩ := branchTable_budget
  obtain ⟨b,hb⟩ := branch_sum c
  exact ⟨b, fun T w h t den hd hh ht => hb T w _ _
    (fun ε j q => hc T w h t den ε j q hd hh ht)⟩

end ECSolve.ShortBox.Teich.RAM
