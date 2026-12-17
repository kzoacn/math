import ECSolve.PaperUniformizerCoeffTerm

namespace ECSolve.FineDigits.Newton.Formula
open ShortBox.Lifted.Grid Signed ECIdentity Digits Finset
open PaperRate PaperRate.LiftedSearch Normalize Primary TraceCRT.BinaryPT
variable {m g : ℕ}

theorem layout_bounds (c : ℕ) : ∃ j, ∀ (D : CurveInput) (m g A : ℕ),
    let n := bitSpan D.q
    m ≤ 7*(input D).d → (input D).d*g ≤ 5*ceilSqrt n → A.log2 ≤ overhead c n →
    axes (width D) m (2*g) ≤ overhead j n ∧ 2 ≤ overhead j n ∧
      2*coordWeight A (2*g)+5 ≤ overhead j n := by
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]
    exact Nat.lt_two_pow_self.le⟩
  have ha : Low (fun _ n => overhead c n) := ⟨c,fun _ _ _ => le_rfl⟩
  have hdim := Low.width_low.add ((Low.const 168).mul hs)
  have hgrid := (Low.const 2).add (((Low.const 10).mul hs).mul
    (((Low.const 3).mul ha).add (Low.const 14)))
  obtain ⟨j,hj⟩ := (hdim.add ((Low.const 2).mul hgrid)).add (Low.const 5)
  refine ⟨j,fun D m g A hm hg hA => ?_⟩
  let n := bitSpan D.q
  change A.log2 ≤ overhead c n at hA
  change _ ≤ overhead j n ∧ 2 ≤ overhead j n ∧ _ ≤ overhead j n
  let s := ceilSqrt n
  have ht : width D+168*s+2*(2+10*s*(3*overhead c n+14))+5 ≤ overhead j n :=
    hj 0 n (bitSpan_gt_one _)
  have hd : (input D).d ≤ 4*s := dim_bound n
  have hu : g*m ≤ 7*((input D).d*g) := by nlinarith
  have hv : g ≤ 5*s := (Nat.le_mul_of_pos_left _ (input D).hd).trans hg
  have hw : 2*g*(3*A.log2+14) ≤ 10*s*(3*overhead c n+14) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hn : 2*g*(2*m)+m ≤ 168*s := by nlinarith
  unfold axes coordWeight
  omega

theorem grid_batch_budget (c h₀ : ℕ) : ∃ s, ∀ (D : CurveInput) (m g A : ℕ),
    let n := bitSpan D.q
    let M := 2*order (input D).B (input D).d (radix D) (width D)
    ∀ {F : Type} [Field F] (unit : List F) (rows : List (List F)) (nodes : List F)
      (w : Word (input D).B (input D).d) (j : Edge.Step w)
      (v : Pullback.Forms (radix D) (width D)) (ha : 0 < width D) (h : Col (width D) → ℕ)
      (q : Fin (Edge.quotientCount w j.val) → Choice g)
      (L : Layout (Slots (Edge.ordinaryCount w j.val) q) (Fin (Edge.quotientCount w j.val)) m),
      RepresentsAll ha h w v → (input D).d*g ≤ 5*ceilSqrt n → A.log2 ≤ overhead c n →
      nodes.length ≤ overhead h₀ n*(input D).B^2 →
      (∑ r : Coset m (2*g), (formulaBatch M unit rows
        (gridVector w j v q L A (radix_gt_two D) r) nodes).cost) ≤
        overhead s n*(input D).B^6 := by
  obtain ⟨a,ha⟩ := layout_bounds c
  obtain ⟨b,hb⟩ := explicit_batch_budget a h₀
  refine ⟨168+b,fun D m g A {F} _ unit rows nodes w j v hpos h q L hv hg hA hz => ?_⟩
  have hm := Signed.dimension q L
  have ho := (Edge.counts j.isLt).1
  have hk := (Edge.counts j.isLt).2.1
  obtain ⟨hn,ht,hw⟩ := ha D m g A (by omega) hg hA
  let n := bitSpan D.q
  apply le_trans (b := ∑ _ : Coset m (2*g), overhead b n*(input D).B^6)
  · apply sum_le_sum
    intro r _
    have hs := grid_weight q L A (gridLabels (width D) m (2*g)) (offset r) (offset_bound r)
    refine hb D _ unit rows nodes w j v hpos h _ _ _ hv hn hz (fun _ => ht)
      (fun i => (hs.1 i).trans hw) (fun i => ?_)
    exact ⟨(hs.2 i).1.trans hw,(hs.2 i).2.1.trans hw,(hs.2 i).2.2.trans hw⟩
  · rw [sum_const,card_univ,smul_eq_mul,← mul_assoc]
    apply Nat.mul_le_mul_right
    unfold overhead
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (coset_budget j q L (dim_bound n) hg)

end ECSolve.FineDigits.Newton.Formula
