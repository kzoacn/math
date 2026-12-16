import ECSolve.PaperSphereLiftWeight

namespace ECSolve.ShortBox.Teich.RAM
open Primary Finset ECIdentity FineDigits FineDigits.Signed Lifted Grid
open PaperRate PaperRate.LiftedSearch TraceCRT.BinaryPT FineDigits.Newton.Formula.Setup
open FineDigits.Signed.Compress FineDigits.Newton.Formula Digits

theorem branchTable_budget : ∃ b, ∀ (T : CurveInput)
    (w : Digits.Word (input T).B (input T).d)
    (h : Col (LiftedSearch.width T) → ℕ)
    (t : ChartRows (LiftedSearch.width T) (oddInput T).presentation.K)
    (den : ℕ → ℕ) (ε : Degree.Signs (LiftedSearch.width T)) (j : Edge.Step w)
    (q : Fin (Edge.quotientCount w j.val) → Choice (Sphere.depth T)),
    (∀ m, den m = (allLevel (Sphere.A T) m).D) →
    (∀ i, h i ≤ 6*LiftedSearch.width T+2) → t.1.1 ≤ 5 →
    (branchTable (oddInput T).presentation (Sphere.truncation T) (Sphere.A T) (Sphere.degree T)
      (Sphere.depth T) (Sphere.size_gt T) w (Sphere.forms (radix T) (width_pos T) h)
        t den ε j q).cost ≤ overhead b (bitSpan T.q)*Sphere.Y (bitSpan T.q)^6 := by
  obtain ⟨c,hc⟩ := Sphere.limits
  obtain ⟨r,hr⟩ := Sphere.degree_bound
  obtain ⟨l,hl⟩ := layout_bounds c
  obtain ⟨z,hz⟩ := SphereTree.grid_weight_budget c
  have hs : Low (fun _ n => ceilSqrt n) := ⟨1,fun _ n _ => by
    rw [overhead,pow_one]; exact Nat.lt_two_pow_self.le⟩
  have hn : Low (fun _ n => n) := (hs.pow 2).mono (fun _ _ _ => le_ceilSqrt_sq _)
  have h (k : ℕ) : Low (fun _ n => overhead k n) := ⟨k,fun _ _ _ => le_rfl⟩
  obtain ⟨u,hu⟩ := (((((hn.add (h 168)).add (h l)).add (h z)).add (h r)).add
    ((Low.const 2).mul (h c))).add (Low.const 5)
  obtain ⟨b,hb⟩ := compileForms_uniform u
  refine ⟨b,?_⟩
  intro T w h t den ε j q hden hh ht
  let n := bitSpan T.q
  let m := Setup.dim (Edge.ordinaryCount w j.val) q
  let L := Setup.layout (Edge.ordinaryCount w j.val) q
  have hn' : 1 < n := bitSpan_gt_one _
  have hy : 0 < Sphere.Y n := pow_pos (Nat.succ_pos _) _
  have hU : n+overhead 168 n+overhead l n+overhead z n+overhead r n+
      2*overhead c n+5 ≤ overhead u n := hu 0 n hn'
  have ho := (Edge.counts j.isLt).1
  have hq := (Edge.counts j.isLt).2.1
  have hdim := Signed.dimension q L
  have hm : m ≤ 7*(input T).d := by unfold m; omega
  obtain ⟨_,ha,hA,hd,hg,_,hM,_⟩ := hc T
  have hlog := (Nat.log2_le_self _).trans hA
  have hax := (hl T m _ _ hm (Sphere.depth_bound T) hlog).1
  have hw := hz T m _ _ w j (width_pos T) h q L (Sphere.bounded _ w hh) (Sphere.depth_bound T) hlog
  have hcos : 2^axisCount m (2*Sphere.depth T) ≤ overhead 168 n := by
    rw [← Fintype.card_fin (2^axisCount m (2*Sphere.depth T)),
      Fintype.card_congr (cosetOrder m (2*Sphere.depth T))]
    exact coset_budget j q L (dim_bound n) (Sphere.depth_bound T)
  obtain ⟨h₁,h₂⟩ := input_size T
  have hs' {x k : ℕ} (hx : x ≤ k*Sphere.Y n^2) (hk : k+1 ≤ overhead u n) :
      x+1 ≤ overhead u n*Sphere.Y n^2 := by
    apply le_trans _ (Nat.mul_le_mul_right _ hk)
    rw [add_mul,one_mul]
    exact Nat.add_le_add hx (pow_pos hy 2)
  unfold branchTable
  rw [hden]
  refine hb _ n _ _ _ _ _ _ _ _ _ _ _ hn' hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun s i => (hw s i).trans ?_) (hs' hM ?_) (hs' (hr T) ?_)
  all_goals unfold n m at *; omega

end ECSolve.ShortBox.Teich.RAM
