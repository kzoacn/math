import ECSolve.PaperSphereLiftPacked
import ECSolve.PaperSphereLiftAggregate

namespace ECSolve.FineDigits.Sphere
open Primary ECIdentity Digits ShortBox ShortBox.Teich PaperRate PaperRate.LiftedSearch
open Signed TraceRead TraceCRT.BinaryPT Finset Newton.Formula.Setup

theorem level_low {a m : ℕ → ℕ → ℕ} (ha : Low a) (hm : Low m) :
    Low (fun p n => RAM.levelWork (a p n) (m p n)) := by
  have v := (ha.pow 2).add (Low.const 1)
  have h : Low (fun p n => cutoff (a p n) (m p n)) :=
    (((Low.const 4).mul hm).mul (v.pow 2)).mono (fun _ _ _ => Nat.div_le_self _ _)
  have x := h.add (Low.const 1)
  have w := (Low.const 4096).mul (x.pow 5)
  have z := ((Low.const 2).mul (v.mul x)).add (Low.const 2)
  exact (Low.const 4).add ((hm.add (Low.const 1)).mul (z.mul w))

theorem level_budget : ∃ k, ∀ D : CurveInput,
    (RAM.levelTable (A D) (7*(input D).d)).cost ≤ overhead k (bitSpan D.q) := by
  obtain ⟨c,hc⟩ := limits
  have ha : Low (fun _ n => overhead c n) := ⟨c,fun _ _ _ => le_rfl⟩
  have hm := (Low.const 7).mul Low.dim_low
  obtain ⟨k,hk⟩ := (hm.add (Low.const 1)).mul ((level_low ha hm).add (Low.const 8))
  exact ⟨k,fun T => (RAM.levelTable_cost _ _).trans
    (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (RAM.levelWork_mono (hc T).2.2.1 le_rfl) _)) (hk 0 _ (bitSpan_gt_one _)))⟩

variable (D : CurveInput)

/-- Full sign-table scan and comparisons, the bounded lookup in the
shared level table, and computation of all degree and mass parameters. -/
def metadataAt (m : ℕ) :=
  let a := LiftedSearch.width D
  let d := (input D).d
  (7*d+1) * RAM.metadata a (7*d) (depth D) (A D) (top D) +
    128*(a+1)*(2^(3*a-1)+1) + 32*(m+7*d+1)

def metadataCharge :=
  (RAM.levelTable (A D) (7*(input D).d)).cost +
    ∑ _ : Degree.Signs (LiftedSearch.width D), ∑ j : Edge.Step
        (digits _ _ _ (capacity' D)),
      ∑ q : Fin (Edge.quotientCount (digits _ _ _ (capacity' D)) j.val) → Choice (depth D),
        metadataAt D (Newton.Formula.Setup.dim
          (Edge.ordinaryCount (digits _ _ _ (capacity' D)) j.val) q)

theorem metadataAt_budget : ∃ k, ∀ (T : CurveInput) (m : ℕ),
    m ≤ 7*(input T).d → metadataAt T m ≤ overhead k (bitSpan T.q) := by
  obtain ⟨c,hc⟩ := limits
  obtain ⟨r,hr⟩ := RAM.metadata_budget c
  have h (i : ℕ) : Low (fun _ n => overhead i n) := ⟨i,fun _ _ _ => le_rfl⟩
  have hm := (Low.const 7).mul Low.dim_low
  have hc₁ := (hm.add (Low.const 1)).mul (h r)
  have hc₂ := ((Low.const 128).mul (Low.width_low.add (Low.const 1))).mul
    ((h 15).add (Low.const 1))
  obtain ⟨k,hk⟩ := (hc₁.add hc₂).add ((Low.const 32).mul ((hm.add hm).add (Low.const 1)))
  refine ⟨k,fun T m hdim => ?_⟩
  obtain ⟨_,_,ha,_,_,ht,_⟩ := hc T
  have he := hr T _ _ _ _ le_rfl (depth_bound T) ha ht
  have hs := signs_bound T
  rw [Fintype.card_fun,Fintype.card_bool,column_count] at hs
  apply le_trans _ (hk 0 _ (bitSpan_gt_one _))
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ he)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hs _)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hdim _) _))

theorem metadataCharge_budget : ∃ k, ∀ T : CurveInput,
    metadataCharge T ≤ overhead k (bitSpan T.q) := by
  obtain ⟨c,hc⟩ := metadataAt_budget
  obtain ⟨b,hb⟩ := RAM.branch_sum c
  obtain ⟨a,ha⟩ := level_budget
  have h (i : ℕ) : Low (fun _ n => overhead i n) := ⟨i,fun _ _ _ => le_rfl⟩
  obtain ⟨k,hk⟩ := (h a).add (h b)
  refine ⟨k,fun T => (Nat.add_le_add (ha T) ?_).trans (hk 0 _ (bitSpan_gt_one _))⟩
  refine le_trans (hb T _ _ 1 ?_) (Nat.mul_one _).le
  intro ε j q
  rw [mul_one]
  exact hc T _ (RAM.cached_dim _ j q)

end ECSolve.FineDigits.Sphere
