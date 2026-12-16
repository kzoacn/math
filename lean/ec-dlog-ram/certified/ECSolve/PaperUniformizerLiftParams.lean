import ECSolve.PaperUniformizerLiftSum

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset TraceRead ECIdentity FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup
open FineDigits.Signed.Compress FineDigits.Newton.Formula Digits

/-- Charge the two powers defining the mass, the depth scans and layout
lookups in Free.count, and the arithmetic of the interpolation degree.
Square roots are on the integer RAM. The level denominator is an input. -/
def metadata (a m g A D : ℕ) := 4096*(a+m+g+A+D+1)^8

def withDenominator (den : ℕ) (T : CurveInput) (A D s : ℕ) {g : ℕ}
    (w : Digits.Word (input T).B (input T).d) (j : Edge.Step w)
    (ha : 0 < LiftedSearch.width T) (h : Col (LiftedSearch.width T) → ℕ)
    (q : Fin (Edge.quotientCount w j.val) → Choice g)
    (u : List (oddInput T).presentation.K) (rows : List (List (oddInput T).presentation.K)) :=
  let a := LiftedSearch.width T
  let m := Newton.Formula.Setup.dim (Edge.ordinaryCount w j.val) q
  let L := Newton.Formula.Setup.layout (Edge.ordinaryCount w j.val) q
  let N := den^(2*g)*(A^2+1)^Free.count (2*g) (levels L q)
  let M := 2*FineDigits.order (input T).B (input T).d (radix T) a
  let d := heightLimit (radix T) M a A m g D
  let z := compile (oddInput T).presentation N M s d (radix_gt_two T) w j ha h q A u rows
  (⟨z.val,metadata a m g A D+z.cost⟩ : Run _)

theorem metadata_budget (c : ℕ) : ∃ b, ∀ (T : CurveInput) (g A D m : ℕ),
    let n := bitSpan T.q
    m ≤ 7*(input T).d → (input T).d*g ≤ 5*ceilSqrt n → A ≤ overhead c n → D ≤ overhead c n →
    metadata (LiftedSearch.width T) m g A D ≤ overhead b n := by
  have hc : Low (fun _ n => overhead c n) := ⟨c,fun _ _ _ => le_rfl⟩
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hm := (Low.const 7).mul Low.dim_low
  have hg := (Low.const 5).mul hs
  have h := ((((Low.width_low.add hm).add hg).add hc).add hc).add (Low.const 1)
  obtain ⟨b,hb⟩ := (Low.const 4096).mul (h.pow 8)
  refine ⟨b,fun T g A D m hm hg hA hD => ?_⟩
  have hG := (Nat.le_mul_of_pos_left _ (input T).hd).trans hg
  apply le_trans _ (hb 0 (bitSpan T.q) (bitSpan_gt_one _))
  change _ ≤ metadata (LiftedSearch.width T) (7*(input T).d) (5*ceilSqrt (bitSpan T.q))
    (overhead c (bitSpan T.q)) (overhead c (bitSpan T.q))
  unfold metadata
  gcongr

theorem level_budget (c : ℕ) : ∃ b, ∀ (T : CurveInput) (g A D s : ℕ),
    let n := bitSpan T.q
    let B := (oddInput T).presentation
    let a := LiftedSearch.width T
    ∀ (w : Digits.Word (input T).B (input T).d) (ha : 0 < a) (h : Col a → ℕ)
      (u : Degree.Signs a → List B.K) (rows : Degree.Signs a → List (List B.K)),
      h (Digits.first ha) = 0 → (∀ i, h i ≤ 6*a+2) →
      (input T).d*g ≤ 5*ceilSqrt n → A ≤ overhead c n → D ≤ overhead c n →
      s ≤ 5 → (A^2+1)^g ≤ overhead c n*(input T).B →
      (∑ ε, ∑ _ : Fin a, ∑ j : Edge.Step w, ∑ q : Fin (Edge.quotientCount w j.val) → Choice g,
        let m := Newton.Formula.Setup.dim (Edge.ordinaryCount w j.val) q
        (withDenominator (allLevel A m).D T A D s w j ha h q (u ε) (rows ε)).cost) ≤
          overhead b n*(input T).B^6 := by
  obtain ⟨k,hk⟩ := compile_budget c
  obtain ⟨l,hl⟩ := metadata_budget c
  have hh (i : ℕ) : Low (fun _ n => overhead i n) := ⟨i,fun _ _ _ => le_rfl⟩
  obtain ⟨t,ht⟩ := (hh l).add (hh k)
  obtain ⟨b,hb⟩ := sum_budget t
  refine ⟨b,fun T g A D s w ha h u rows hzero hbound hg hA hD hs hY => ?_⟩
  apply hb T g w _ hg
  intro ε i j q
  have hm := dim_le (Edge.ordinaryCount w j.val) q
  have ho := (Edge.counts j.isLt).1
  have hq := (Edge.counts j.isLt).2.1
  apply le_trans _ (Nat.mul_le_mul_right ((input T).B^6) (ht 0 (bitSpan T.q) (bitSpan_gt_one _)))
  rw [add_mul]
  have he := hl T g A D (Newton.Formula.Setup.dim (Edge.ordinaryCount w j.val) q)
    (by omega) hg hA hD
  exact Nat.add_le_add (he.trans (Nat.le_mul_of_pos_right _ (pow_pos (input T).hb.pos _)))
    (hk T g A D s w j ha h q (u ε) (rows ε) hzero hbound hg hA hD hs hY)

end ECSolve.ShortBox.Teich.RAM
