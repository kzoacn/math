import ECSolve.PaperUniformizerLiftWork
import ECSolve.PaperQuotientSplitNewtonRoom

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset ECIdentity Joint FineDigits FineDigits.Signed Lifted Grid
open Normalize PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup
open FineDigits.Signed.Compress FineDigits.Newton.Formula Digits

private theorem hlow (k : ℕ) : Low (fun _ n => overhead k n) := ⟨k,fun _ _ _ => le_rfl⟩

theorem table_uniform (c : ℕ) : ∃ j, ∀ (B : Presentation) (q Y M n a A m g D s r : ℕ)
    (d : Fin m → ℕ) (xs : Tag a → ℕ → B.K) (F : Tag a → Newton.Formula r),
    let u := overhead c q
    1 < q → 0 < Y → B.degree ≤ u → B.p.log2 ≤ u → n ≤ u → a ≤ u → A ≤ u →
    m ≤ u → g ≤ u → D ≤ u → s ≤ u → r ≤ u → (∀ i, (F i).weight ≤ u) →
    M ≤ u*Y^2 → (A^2+1)^g ≤ u*Y →
    (table B (Free.mass (allLevel A m) (2*g) d) M s (heightLimit n M a A m g D) xs F).cost ≤
      overhead j q*Y^6 := by
  obtain ⟨b,hb⟩ := heightLimit_uniform c
  obtain ⟨k,hk⟩ := ((((hlow c).add (hlow c)).add (hlow b)).add (Low.const 1))
  obtain ⟨j,hj⟩ := work_uniform k
  refine ⟨j,fun B q Y M n a A m g D s r d xs F hq hy hr hp hn ha hA hm hg hD hs ht hw hM hY => ?_⟩
  have h := hk 0 q hq
  have he := hb hq hn ha hA hm hg hD hM hY
  apply (table_cost B _ M s _ xs F hw).trans
  have hu : overhead c q + overhead c q + overhead b q + 1 ≤ overhead k q := h
  have hle : overhead c q ≤ overhead k q := by omega
  have hm' := liftBits_mono (hA.trans hle) (hm.trans hle)
    (show 2*g ≤ overhead k q by omega)
  have hx {u z : ℕ} (hh : z ≤ u*Y^2) (hk : u+1 ≤ overhead k q) :
      z+1 ≤ overhead k q * Y^2 := by
    apply le_trans _ (Nat.mul_le_mul_right _ hk)
    rw [add_mul,one_mul]
    have := pow_pos hy 2
    omega
  exact hj hq hy (hr.trans hle) (hp.trans hle) ((mass_bits d).trans hm') (hs.trans hle)
    hle (ha.trans hle) (ht.trans hle) (hx hM (by omega)) (hx he (by omega))

theorem grid_uniform (c : ℕ) : ∃ j_rate, ∀ (T : CurveInput) (m g A D s : ℕ),
    let n := bitSpan T.q
    let Y := (input T).B
    let M := 2*FineDigits.order Y (input T).d (radix T) (PaperRate.LiftedSearch.width T)
    let B := (oddInput T).presentation
    ∀ (w : Digits.Word Y (input T).d) (j : Edge.Step w)
      (ha : 0 < PaperRate.LiftedSearch.width T) (h : Col (PaperRate.LiftedSearch.width T) → ℕ)
      (q : Fin (Edge.quotientCount w j.val) → Choice g)
      (L : Layout (Slots (Edge.ordinaryCount w j.val) q) (Fin (Edge.quotientCount w j.val)) m)
      (xs : Tag (PaperRate.LiftedSearch.width T) → ℕ → B.K) (r : Coset m (2*g)),
      RepresentsAll ha h w (forms (radix T) ha h) → (input T).d*g ≤ 5*ceilSqrt n →
      A ≤ overhead c n → D ≤ overhead c n → s ≤ 5 → (A^2+1)^g ≤ overhead c n*Y →
      (table B (Free.mass (allLevel A m) (2*g) (levels L q)) M s
        (heightLimit (radix T) M (PaperRate.LiftedSearch.width T) A m g D) xs
        (gridVector w j (forms (radix T) ha h) q L A (radix_gt_two T) r)).cost ≤
          overhead j_rate n*Y^6 := by
  obtain ⟨a,ha⟩ := layout_bounds c
  obtain ⟨b,hb⟩ := grid_weight_budget c
  obtain ⟨l,hl⟩ := order_le
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hq : Low (fun _ n => n) := (hs.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  have hdim := ((Low.const 7).mul Low.dim_low).add ((Low.const 5).mul hs)
  have hbase := (((hq.add Low.width_low).add (hlow 7)).add hdim).add (Low.const 5)
  have hrest := (((hlow a).add (hlow b)).add (hlow c)).add ((Low.const 2).mul (hlow l))
  obtain ⟨u,hu⟩ := hbase.add hrest
  obtain ⟨z,hz⟩ := table_uniform u
  refine ⟨z,fun T m g A D s w j hpos h q L xs r hv hg hA hD h₅ hY => ?_⟩
  let n := bitSpan T.q
  have hN : 1 < n := bitSpan_gt_one _
  have hm := Signed.dimension q L
  have ho := (Edge.counts j.isLt).1
  have hk := (Edge.counts j.isLt).2.1
  have hm' : m ≤ 7*(input T).d := by omega
  have hg' : g ≤ 5*ceilSqrt n := (Nat.le_mul_of_pos_left g (input T).hd).trans hg
  have hA' := (Nat.log2_le_self A).trans hA
  have hax := (ha T m g A hm' hg hA').1
  have hw := hb T m g A w j hpos h q L hv hg hA' r
  have hU : n+PaperRate.LiftedSearch.width T+overhead 7 n+(7*(input T).d+5*ceilSqrt n)+5+
      (overhead a n+overhead b n+overhead c n+2*overhead l n) ≤ overhead u n := hu 0 n hN
  have hB : radix T ≤ overhead 7 n := radix_bound _ hN
  have hi := input_size T
  have hM := (hl T).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (PaperRate.Admissible.grouped_bounds (selector T.presentation.p) n).1 2))
  apply hz _ n _ _ _ _ _ _ _ _ _ _ _ _ _ hN (input T).hb.pos
  all_goals unfold n at *
  all_goals try omega
  · intro i; have := hw i; omega
  · apply (Nat.mul_le_mul_left 2 hM).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · exact hY.trans (Nat.mul_le_mul_right _ (by omega))

end ECSolve.ShortBox.Teich.RAM
