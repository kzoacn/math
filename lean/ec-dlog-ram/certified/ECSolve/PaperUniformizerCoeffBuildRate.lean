import ECSolve.PaperUniformizerCoeffBuild

namespace ECSolve.FineDigits.Newton.Formula.Setup
open TraceRead ECIdentity Digits Signed ShortBox.Lifted.Grid
open PaperRate PaperRate.LiftedSearch Normalize Primary TraceCRT.BinaryPT

theorem low_tariff {a b : ℕ → ℕ → ℕ} (ha : Low a) (hb : Low b) :
    Low (fun p n => tariff (a p n) (b p n)) :=
  (Low.const 4).add (ha.mul (hb.add (Low.const 8)))

theorem low_sample {a b : ℕ → ℕ → ℕ} (ha : Low a) (hb : Low b) :
    Low (fun p n => sampleCost (a p n) (b p n)) := by
  have t := (((low_tariff ha (Low.const 16)).add hb).add (Low.const 4))
  have s := ((Low.const 4).mul t).add (Low.const 12)
  have x := ha.add (Low.const 1)
  exact (low_tariff ((Low.const 1).add (ha.add (ha.mul ha))) s).add
    (((Low.const 32).mul x).mul x)

theorem low_build {g m u : ℕ → ℕ → ℕ} (hg : Low g) (hm : Low m) (hu : Low u) :
    Low (fun p n => buildCost (PaperRate.dimension n) (places n) (g p n) (m p n) (u p n)) := by
  have a := Low.width_low
  have d := Low.dim_low
  have a' := a.add (Low.const 1)
  have d' := d.add (Low.const 1)
  have x := (Low.const 3).mul a
  have y := x.mono (g := fun _ n => 3*places n-1) (fun _ _ _ => Nat.sub_le ..)
  have arg := ((Low.const 128).mul d').mul d'
  have coord := (((Low.const 128).mul a').mul a').mul a'
  have adjust := (Low.const 64).mul (x.add (Low.const 1))
  have form := (arg.add (low_tariff y coord)).add adjust
  have f := form.add adjust
  have ext := ((((f.add (low_tariff d f)).add f).add
    (low_tariff ((Low.const 2).mul d) f)).add ((Low.const 64).mul d'))
  have col := low_tariff y (low_sample a (form.add (Low.const 8)))
  have base := ((low_tariff ((Low.const 4).mul d) col).add (low_tariff d col)).add
    (low_tariff (x.add (x.pow 2)) (low_sample a ext))
  have t := ((((Low.const 128).mul (arg.add (Low.const 1))).mul
    (hg.add (Low.const 1))).mul (hm.add (Low.const 1))).mul d'
  exact base.add (low_tariff ((Low.const 1).add tags_low)
    (t.mul (((Low.const 12).mul hu).add (Low.const 1))))

theorem grid_weight_budget (c : ℕ) : ∃ b, ∀ (D : CurveInput) (m g A : ℕ),
    let n := bitSpan D.q
    ∀ (w : Word (input D).B (input D).d) (j : Edge.Step w)
      (ha : 0 < width D) (h : Col (width D) → ℕ)
      (q : Fin (Edge.quotientCount w j.val) → Choice g)
      (L : Layout (Slots (Edge.ordinaryCount w j.val) q) (Fin (Edge.quotientCount w j.val)) m),
      RepresentsAll ha h w (forms (radix D) ha h) → (input D).d*g ≤ 5*ceilSqrt n →
      A.log2 ≤ overhead c n → ∀ r i,
      (gridVector w j (forms (radix D) ha h) q L A (radix_gt_two D) r i).weight ≤
        overhead b n := by
  obtain ⟨l,hl⟩ := layout_bounds c
  have hc : Low (fun _ n => overhead l n) := ⟨l,fun _ _ _ => le_rfl⟩
  have hw := quadWeight_low Low.width_low (bitBound_low.add hc)
  obtain ⟨a,ha⟩ := (((Low.const 3).mul Low.width_low).add ((Low.const 4).mul Low.dim_low)).add hw
  obtain ⟨b,hb⟩ := allWeight_budget a
  refine ⟨b, fun D m g A w j hpos h q L hv hg hA r i => ?_⟩
  have hm := Signed.dimension q L
  have ho := (Edge.counts j.isLt).1
  have hk := (Edge.counts j.isLt).2.1
  obtain ⟨_,ht,hw⟩ := hl D m g A (by omega) hg hA
  let n := bitSpan D.q
  let u := bitBound (radix D) (width D) (input D).d + overhead l n
  have huu : scalarBits (input D).B (input D).d (radix D) (width D) ≤ u := by
    have := endpoint_log D
    unfold scalarBits u bitBound
    omega
  have hc' : overhead l n ≤ u := Nat.le_add_left _ _
  have hs := grid_weight q L A (gridLabels (width D) m (2*g)) (offset r) (offset_bound r)
  unfold gridVector
  apply (explicit_weight (radix_gt_two D) j (digitLabels (width D) m (2*g)) (gridOrd q L A (gridLabels (width D) m (2*g)) (offset r)) (gridPiece q L A (gridLabels (width D) m (2*g)) (offset r)) hv (input D).hb huu
    (fun _ => ht.trans hc') (fun i => (hs.1 i).trans (hw.trans hc')) (fun i =>
      ⟨(hs.2 i).1.trans (hw.trans hc'),(hs.2 i).2.1.trans (hw.trans hc'),
        (hs.2 i).2.2.trans (hw.trans hc')⟩) i).trans
  have hi : 3*width D+4*(input D).d+quadWeight (width D) u ≤ overhead a n :=
    ha (selector D.presentation.p) n (bitSpan_gt_one _)
  apply hb n _ _ _ _ (bitSpan_gt_one _) <;> omega

theorem build_budget (c : ℕ) : ∃ b, ∀ (D : CurveInput) (m g A : ℕ),
    let n := bitSpan D.q
    ∀ (w : Word (input D).B (input D).d) (j : Edge.Step w)
      (ha : 0 < width D) (h : Col (width D) → ℕ)
      (q : Fin (Edge.quotientCount w j.val) → Choice g)
      (L : Layout (Slots (Edge.ordinaryCount w j.val) q) (Fin (Edge.quotientCount w j.val)) m),
      RepresentsAll ha h w (forms (radix D) ha h) → (input D).d*g ≤ 5*ceilSqrt n →
      A.log2 ≤ overhead c n → ∀ r,
      (build (radix_gt_two D) w j ha h q L A r).cost ≤ overhead b n := by
  obtain ⟨u,hu⟩ := grid_weight_budget c
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]
    exact Nat.lt_two_pow_self.le⟩
  have ht : Low (fun _ n => overhead u n) := ⟨u,fun _ _ _ => le_rfl⟩
  obtain ⟨b,hb⟩ := low_build ((Low.const 5).mul hs) ((Low.const 7).mul Low.dim_low) ht
  refine ⟨b,fun D m g A w j ha h q L hv hg hA r => ?_⟩
  apply (build_cost _ _ _ _ _ _ _ _ _ (hu D m g A w j ha h q L hv hg hA r)).trans
  apply le_trans _ (hb 0 (bitSpan D.q) (bitSpan_gt_one _))
  have hm := Signed.dimension q L
  have ho := (Edge.counts j.isLt).1
  have hk := (Edge.counts j.isLt).2.1
  have hm' : m ≤ 7*PaperRate.dimension (bitSpan D.q) := by
    change m ≤ 7*(input D).d
    omega
  have hg' := (Nat.le_mul_of_pos_left g (input D).hd).trans hg
  unfold buildCost treeCost overheadPerNode tariff
  change _ ≤ inputCost (input D).d (width D) + _
  gcongr <;> exact le_rfl

end ECSolve.FineDigits.Newton.Formula.Setup
